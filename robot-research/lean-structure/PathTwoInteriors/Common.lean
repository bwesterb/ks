import PathTwoInteriors.Tests

/-! # Type 14: the common notation, and the four tests in that notation -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers

namespace PathTwoInteriors

/-- The notation of 064zy §1. -/
structure Co (R u a T n t M L Z w g X Δ J q j V W e : ℝ) : Prop where
  R0 : 0 < R
  a0 : a ≠ 0
  n0 : n ≠ 0
  t0 : t ≠ 0
  hT : T * (1 + a ^ 2) = a - u
  ht : t * Δ = n * X + T
  hM : M = 1 + R
  hL : L = 1 + u ^ 2
  hZ : Z = L + R * T ^ 2
  hw : w = u - R * T
  hg : g = u + T
  hX : X = 1 + u * g
  hΔ : Δ = 1 + u * w
  hJ : J = 1 + M * n * u
  hq : q = L - R * (n * T)
  hj : j = M * L * n + R * T
  hV : V = 1 + R * n ^ 2
  hW : W = 1 + M * n ^ 2
  he : e = 1 + n * w

variable {b R u a T n t M L Z w g X Δ J q j V W e : ℝ}

theorem Pa.co (h : Pa b u a T n t) : ∃ M L Z w g X Δ J q j V W e, Co (b ^ 2) u a T n t M L Z w g X Δ J q j V W e := by
  obtain ⟨hb, a0, ht, hn, ⟨-, -, n0, t0⟩, -⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨by positivity, a0, n0, t0, ht, hn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Co.pos (m : Co R u a T n t M L Z w g X Δ J q j V W e) : 1 < M ∧ 1 ≤ L ∧ 1 ≤ Z ∧ 1 < V ∧ 1 < W ∧ V < W ∧ 0 < 1 + a ^ 2 := by
  have R0 := m.R0
  have n2 : 0 < n ^ 2 := by have := m.n0; positivity
  have L1 : 1 ≤ L := by rw [m.hL]; have := sq_nonneg u; linarith
  refine ⟨by rw [m.hM]; linarith, L1, by rw [m.hZ]; have : 0 ≤ R * T ^ 2 := by positivity
                                         linarith, ?_, ?_, ?_, by positivity⟩
  · rw [m.hV]; have : 0 < R * n ^ 2 := by positivity
    linarith
  · rw [m.hW, m.hM]; have : 0 < (1 + R) * n ^ 2 := by positivity
    linarith
  · rw [m.hV, m.hW, m.hM]; linarith

/-- Identities without `n`. -/
theorem Co.id1 (m : Co R u a T n t M L Z w g X Δ J q j V W e) : X - Δ = M * (u * T) ∧ Δ + R * X = M * L ∧ Z = Δ + R * (T * g) ∧ q * Δ - R * (n * u * Z) = L * (Δ - R * (n * g)) ∧ (w - M * n) * X = -(M * (n * X + T)) + g * Δ ∧ R * (n * X + T) + n * Δ = j ∧ q - n * 0 = L - R * (n * T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m.hX, m.hΔ, m.hw, m.hg, m.hM]; ring
  · rw [m.hX, m.hΔ, m.hw, m.hg, m.hM, m.hL]; ring
  · rw [m.hZ, m.hΔ, m.hw, m.hg, m.hL]; ring
  · rw [m.hq, m.hΔ, m.hZ, m.hw, m.hg, m.hL]; ring
  · rw [m.hX, m.hΔ, m.hw, m.hg, m.hM]; ring
  · rw [m.hX, m.hΔ, m.hw, m.hg, m.hj, m.hM, m.hL]; ring
  · rw [m.hq]; ring

/-- The axis of `A`. -/
theorem Co.axis (m : Co R u a T n t M L Z w g X Δ J q j V W e) : (1 - a * T) * (1 + a ^ 2) = 1 + u * a ∧ g = a * (1 - a * T) ∧ X - a * T = (1 + a ^ 2) * (1 - a * T) ^ 2 := by
  have A0 := m.pos.2.2.2.2.2.2
  have e1 : (1 - a * T) * (1 + a ^ 2) = 1 + u * a := by linear_combination (-a) * m.hT
  have e2 : g = a * (1 - a * T) := by rw [m.hg]; refine mul_right_cancel₀ A0.ne' ?_; linear_combination (1 + a ^ 2) * m.hT
  refine ⟨e1, e2, ?_⟩
  rw [m.hX]; have : (1 + a ^ 2) * (1 - a * T) ^ 2 = (1 - a * T) * (1 + u * a) := by rw [← e1]; ring
  rw [this, e2]; ring

theorem mxl {K a b c B : ℝ} (h1 : K * (a * c) < B) (h2 : K * (b * c) < B) : K * (max a b * c) < B := by rcases max_choice a b with h | h <;> rw [h] <;> assumption
theorem mxr {K a b c B : ℝ} (h1 : K * (c * a) < B) (h2 : K * (c * b) < B) : K * (c * max a b) < B := by rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem Pa.ad' (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) {c xC yC xE yE : ℝ} (hc : c * J = M * n - w) (hxC : xC * Δ = Z) (hyC : yC * Δ = Z - c * L * g) (hxE : xE * q = -(n * u * Z)) (hyE : yE * q = -(n * u * Z + c * L * (T + n))) (q0 : q ≠ 0) (Δ0 : Δ ≠ 0) (J0 : J ≠ 0)
    (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (kB : -n₂ ≤ -(T * c) ∧ -(T * c) ≤ l₂) (kC : (-n₁ ≤ xC ∧ xC ≤ l₁) ∧ -n₂ ≤ yC ∧ yC ≤ l₂) (kE : (-n₁ ≤ xE ∧ xE ≤ l₁) ∧ -n₂ ≤ yE ∧ yE ≤ l₂) (kf : (-n₁ ≤ 1 - a * T ∧ 1 - a * T ≤ l₁) ∧ -n₂ ≤ 1 - a * T ∧ 1 - a * T ≤ l₂)
    (c11 : R * (n₁ * l₁) < Z) (c12 : R * (n₁ * l₂) < Z + L * c ^ 2) (c21 : R * (n₂ * l₁) < Z + L * c ^ 2) (c22 : R * (n₂ * l₂) < Z + L * c ^ 2) : False := by
  have hM := m.hM; have hw := m.hw; have hg := m.hg
  subst hR; rw [hM, hw] at hc; rw [hg] at hyC
  have e1 : xC = Z / Δ := by rw [eq_div_iff Δ0]; exact hxC
  have e2 : yC = (Z - c * L * (u + T)) / Δ := by rw [eq_div_iff Δ0]; exact hyC
  have e3 : xE = -(n * u * Z) / q := by rw [eq_div_iff q0]; exact hxE
  have e4 : yE = -(n * u * Z + c * L * (T + n)) / q := by rw [eq_div_iff q0]; exact hyE
  rw [e1, e2] at kC; rw [e3, e4] at kE
  exact h.ad m.hL m.hq m.hZ (by rw [m.hΔ, hw]) (by rw [m.hJ, hM]) hc m.axis.1 q0 Δ0 J0 l₁ n₁ l₂ n₂ hl₁ hl₂ hn₁ kB.1 kB.2 kC.1.1 kC.1.2 kC.2.1 kC.2.2 kE.1.1 kE.1.2 kE.2.1 kE.2.2 kf.1.1 kf.1.2 kf.2.1 kf.2.2 (by linarith) (by linarith) (by linarith) (by linarith)

/-- `x = Δ / j`. -/
theorem Pa.be' (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) {x : ℝ} (u0 : u ≠ 0) (Δ0 : Δ ≠ 0) (j0 : j ≠ 0) (hx : x * j = Δ)
    (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (kA : (-n₁ ≤ 1 / u ∧ 1 / u ≤ l₁) ∧ -n₂ ≤ (1 - R * (n * T)) / u ∧ (1 - R * (n * T)) / u ≤ l₂) (kC : -n₂ ≤ -n ∧ -n ≤ l₂) (kD : (-n₁ ≤ x ∧ x ≤ l₁) ∧ -n₂ ≤ -n + W * x ∧ -n + W * x ≤ l₂) (kf : (-n₁ ≤ 1 / a ∧ 1 / a ≤ l₁) ∧ -n₂ ≤ 1 / a ∧ 1 / a ≤ l₂)
    (c11 : n₁ * l₁ < 1) (c12 : n₁ * l₂ < V) (c21 : n₂ * l₁ < V) (c22 : n₂ * l₂ < V) : False := by
  have hj := m.id1.2.2.2.2.2.1; rw [← m.ht] at hj
  subst hR
  have e0 : (b ^ 2 * t + n) * Δ = j := by linarith
  have e1 : b ^ 2 * t + n ≠ 0 := by intro h0; apply j0; rw [← e0, h0, zero_mul]
  have e2 : x = 1 / (b ^ 2 * t + n) := by rw [eq_div_iff e1]; refine mul_right_cancel₀ Δ0 ?_; rw [mul_assoc, e0, hx, one_mul]
  have e3 : -n + W * x = (1 - b ^ 2 * (n * (t - n))) / (b ^ 2 * t + n) := by rw [e2, eq_div_iff e1, m.hW, m.hM]; field_simp; ring
  rw [e3, e2] at kD
  exact h.be m.hV e1 l₁ n₁ l₂ n₂ hl₁ hl₂ hn₁ kA.1.1 kA.1.2 kA.2.1 kA.2.2 kC.1 kC.2 kD.1.1 kD.1.2 kD.2.1 kD.2.2 kf.1.1 kf.1.2 kf.2.1 kf.2.2 c11 c22 c12 c21

/-- `x = 1 / (M n)`, `y = 1 / e`, `z = 1 / (M n - a)`. -/
theorem Pa.ce' (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) {x y z : ℝ} (hx : x * (M * n) = 1) (hy : y * (M * e) = 1) (hz : z * (M * n - a) = 1)
    (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (kB : (-n₁ ≤ x ∧ x ≤ l₁) ∧ -n₂ ≤ -n ∧ -n ≤ l₂) (kA : (-n₁ ≤ -n + w * W * y ∧ -n + w * W * y ≤ l₁) ∧ -n₂ ≤ -n + u * W * (M * y) ∧ -n + u * W * (M * y) ≤ l₂) (kD : -n₂ ≤ R * t ∧ R * t ≤ l₂) (kf : (-n₁ ≤ -n + W * z ∧ -n + W * z ≤ l₁) ∧ -n₂ ≤ -n + W * z ∧ -n + W * z ≤ l₂)
    (c11 : M * (n₁ * l₁) < 1) (c12 : n₁ * l₂ < V) (c21 : n₂ * l₁ < V) (c22 : n₂ * l₂ < V) : False := by
  have hM := m.hM; have hw := m.hw; have he := m.he
  have M0 : M ≠ 0 := by have := m.pos.1; positivity
  have e0 : e ≠ 0 := by rintro rfl; rw [mul_zero, mul_zero] at hy; exact zero_ne_one hy
  have k0 : M * n - a ≠ 0 := by intro h0; rw [h0, mul_zero] at hz; exact zero_ne_one hz
  have n0 := m.n0
  have e1 : x = 1 / (M * n) := by rw [eq_div_iff (mul_ne_zero M0 n0)]; exact hx
  have e2 : w * W * y = (u - b ^ 2 * T) * W / (M * e) := by rw [eq_div_iff (mul_ne_zero M0 e0), mul_assoc, hy, hw, hR]; ring
  have e3 : u * W * (M * y) = u * W / e := by rw [eq_div_iff e0]; linear_combination (u * W) * hy
  rw [e1] at kB; rw [e2, e3] at kA
  refine h.ce (r := -n + W * z) (by rw [hM, hR]) (by rw [m.hV, hR]) m.hW (by rw [he, hw, hR]) ?_ e0 k0 l₁ n₁ l₂ n₂ hl₁ hl₂ hn₁ kB.1.1 kB.1.2 kB.2.1 kB.2.2 kA.1.1 kA.1.2 kA.2.1 kA.2.2 (by rw [← hR]; exact kD.1) (by rw [← hR]; exact kD.2) kf.1.1 kf.1.2 kf.2.1 kf.2.2 (by linarith) c22 c12 c21
  rw [m.hW]; rw [m.hW] at *; linear_combination (1 + M * n ^ 2) * hz

/-- `σ = -1 / (R M t)`, `y = 1 / (w - M n)`, `z = 1 / (1 + a n)`. -/
theorem Pa.cd' (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) {σ y z : ℝ} (hσ : σ * (R * M * t) = -1) (hy : y * (w - M * n) = 1) (hz : z * (M * (1 + a * n)) = 1)
    (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (kB : (-n₁ ≤ n ∧ n ≤ l₁) ∧ -n₂ ≤ n - W * σ ∧ n - W * σ ≤ l₂) (kA : (-n₁ ≤ n + W * y ∧ n + W * y ≤ l₁) ∧ -n₂ ≤ n + W * y + R * g * W * σ * y ∧ n + W * y + R * g * W * σ * y ≤ l₂) (kE : -n₂ ≤ -σ ∧ -σ ≤ l₂) (kf : (-n₁ ≤ n - a * W * z ∧ n - a * W * z ≤ l₁) ∧ -n₂ ≤ n - a * W * z ∧ n - a * W * z ≤ l₂)
    (c11 : M * (n₁ * l₁) < 1) (c12 : M * (n₁ * l₂) < 1 + R * M * W * σ ^ 2) (c21 : M * (n₂ * l₁) < 1 + R * M * W * σ ^ 2) (c22 : M * (n₂ * l₂) < 1 + R * M * W * σ ^ 2) : False := by
  have hM := m.hM; have hw := m.hw; have he := m.he; have hg := m.hg
  have w0 : w - M * n ≠ 0 := by intro h0; rw [h0, mul_zero] at hy; exact zero_ne_one hy
  have h0 : 1 + a * n ≠ 0 := by intro h0; rw [h0, mul_zero, mul_zero] at hz; exact zero_ne_one hz
  have e0 : n * (w - M * n) + W = e := by rw [m.hW, he]; ring
  have e1 : n + W * y = e / (w - M * n) := by rw [eq_div_iff w0]; linear_combination e0 + W * hy
  have e2 : n + W * y + R * g * W * σ * y = (e - b ^ 2 * (u + T) * W * -σ) / (w - M * n) := by rw [e1, eq_div_iff w0, ← hR, ← hg, add_mul, div_mul_cancel₀ _ w0]; linear_combination (R * g * W * σ) * hy
  rw [e2, e1] at kA
  refine h.cd (F := n - a * W * z) (s := -σ) (M := M) (e := e) (by rw [hM, hR]) m.hW (by rw [he, hw, hR]) (by rw [← hR]; linarith) ?_ (by rw [← hR, ← hw]; exact w0) h0 l₁ n₁ l₂ n₂ hl₁ hl₂ hn₁ kB.1.1 kB.1.2 (by linarith [kB.2.1]) (by linarith [kB.2.2]) ?_ ?_ ?_ ?_ kE.1 kE.2 kf.1.1 kf.1.2 kf.2.1 kf.2.2 (by linarith) ?_ ?_ ?_
  · rw [m.hW]; linear_combination (-(a * (1 + M * n ^ 2))) * hz
  · rw [← hR, ← hw]; exact kA.1.1
  · rw [← hR, ← hw]; exact kA.1.2
  · rw [← hR, ← hw, hR]; exact kA.2.1
  · rw [← hR, ← hw, hR]; exact kA.2.2
  · rw [neg_sq, ← hR]; linarith
  · rw [neg_sq, ← hR]; linarith
  · rw [neg_sq, ← hR]; linarith

end PathTwoInteriors
