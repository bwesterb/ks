import Mathlib.Tactic

/-! # The inequalities between numbers in 064zd and 064zf -/

namespace ThreeProjections

theorem link {x y z : ℝ} (h : 0 < x * y) (h' : 0 < y * z) : 0 < x * z := by
  have y0 : 0 < y * y := mul_self_pos.2 (right_ne_zero_of_mul h.ne')
  have : 0 < (y * y) * (x * z) := by have := mul_pos h h'; linarith
  exact (mul_pos_iff_of_pos_left y0).1 this

/-- The signs along a failing word `A, B, C, A` (064zf, section 1). -/
theorem sign_chain {a1 a2 a3 a4 b1 b2 b3 b4 g1 g2 g3 c : ℝ} (h1 : 0 < a1 * b1) (h2 : 0 < a2 * b2) (h3 : 0 < a3 * b3) (h4 : 0 < a4 * b4) (k1 : 0 < g1 * a2 * a3) (k2 : 0 < g2 * a3 * a4)
    (k3 : 0 < g3 * b3 * b2) (k4 : 0 < g2 * b2 * b1) (k5 : c * b3 < 0) : 0 < g1 * g3 ∧ 0 < g1 * (a1 * b4) ∧ g2 * (c * b4) < 0 ∧ 0 < g1 * g2 * (a2 * b4) := by
  have s : ∀ {x y : ℝ}, 0 < x * y → 0 < y * x := fun h => by rwa [mul_comm]
  -- everything is compared with `a3`
  have g1a : 0 < g1 * (a2 * a3) := by linarith
  have g3a : 0 < g3 * (a2 * a3) := by
    have e1 : 0 < (a2 * a3) * (b3 * b2) := by have := mul_pos h2 h3; linarith
    have e2 : 0 < (b3 * b2) * g3 := by linarith
    exact s (link e1 e2)
  have g2b : 0 < g2 * (a3 * b4) := by
    have e1 : 0 < g2 * (a3 * a4) := by linarith
    have a : 0 < a3 * a3 := mul_self_pos.2 (left_ne_zero_of_mul h3.ne')
    have e2 : 0 < (a3 * a4) * (a3 * b4) := by have := mul_pos a h4; linarith
    exact link e1 e2
  have g2a : 0 < g2 * (a1 * a2) := by
    have e1 : 0 < g2 * (b2 * b1) := by linarith
    have e2 : 0 < (b2 * b1) * (a1 * a2) := by have := mul_pos h1 h2; linarith
    exact link e1 e2
  refine ⟨link g1a (s g3a), ?_, ?_, ?_⟩
  · have a2' : 0 < a2 * a2 := mul_self_pos.2 (left_ne_zero_of_mul h2.ne')
    have a3' : 0 < a3 * a3 := mul_self_pos.2 (left_ne_zero_of_mul h3.ne')
    have g' : 0 < g2 * g2 := mul_self_pos.2 (left_ne_zero_of_mul g2a.ne')
    have := mul_pos (mul_pos g1a g2b) g2a
    have : 0 < (g2 * g2 * (a2 * a2) * (a3 * a3)) * (g1 * (a1 * b4)) := by linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  · have e : 0 < (-c) * b3 := by linarith
    have e : 0 < (-c) * a3 := link e (s h3)
    have a3' : 0 < a3 * a3 := mul_self_pos.2 (left_ne_zero_of_mul h3.ne')
    have := mul_pos e g2b
    have : 0 < (a3 * a3) * (-(g2 * (c * b4))) := by linarith
    have := (mul_pos_iff_of_pos_left a3').1 this; linarith
  · have a3' : 0 < a3 * a3 := mul_self_pos.2 (left_ne_zero_of_mul h3.ne')
    have := mul_pos g1a g2b
    have : 0 < (a3 * a3) * (g1 * g2 * (a2 * b4)) := by linarith
    exact (mul_pos_iff_of_pos_left a3').1 this

/-- **064zd, section 4, with the cone written out**: one pair of centres has the positive overlap `p`, the two others `-q`, `-r`.  `T` a full turn, `x = β H + γ H'` in the third plane, `s`, `t` the products of `y` with `H`, `H'`. -/
theorem mixed_turn {p q r β γ s t : ℝ} (p0 : 0 < p) (q0 : 0 < q) (r0 : 0 < r) (e0 : 0 < q * r - p) (q1 : 0 < q - p * r) (r1 : 0 < r - p * q) (N0 : 0 < 1 - q ^ 2) (M0 : 0 < 1 - r ^ 2)
    (D0 : 0 < 1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r) (s0 : 0 < s) (t0 : 0 < t) (h1 : 0 < β * (1 - q ^ 2) + γ * (q * r - p)) (h2 : 0 < β * (q * r - p) + γ * (1 - r ^ 2)) (yx : 0 < β * s + γ * t) :
    0 < β * ((q * r - p) * t + r ^ 2 * s) + γ * ((q ^ 2 - p * q * r + p ^ 2) * t + r * (q - p * r) * s) := by
  have c0 : 0 < q ^ 2 - p * q * r + p ^ 2 := by have := mul_pos q0 q1; have := sq_pos_of_pos p0; linarith
  have d0 : 0 < r * (q - p * r) := mul_pos r0 q1
  rcases le_or_gt 0 β with b | b
  · rcases le_or_gt 0 γ with g | g
    · have : β ≠ 0 ∨ γ ≠ 0 := by by_contra k; push Not at k; rw [k.1, k.2] at yx; linarith
      have u1 : 0 < (q * r - p) * t + r ^ 2 * s := by positivity
      have u2 : 0 < (q ^ 2 - p * q * r + p ^ 2) * t + r * (q - p * r) * s := by positivity
      rcases this with k | k
      · have := mul_pos (lt_of_le_of_ne b k.symm) u1; have := mul_nonneg g u2.le; linarith
      · have := mul_pos (lt_of_le_of_ne g k.symm) u2; have := mul_nonneg b u1.le; linarith
    · -- `γ < 0`
      have l0 : 0 < r * (r * (1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r) + p * q * (1 - r ^ 2)) := by positivity
      have a1 := mul_pos l0 yx
      have a2 := mul_pos (mul_pos s0 d0) h2
      have k : 0 < (1 - r ^ 2) ^ 2 * (β * (q * r - p)) + γ * ((1 - r ^ 2) * ((q ^ 2 - p * q * r + p ^ 2) * (1 - r ^ 2) - r * (r * (1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r) + p * q * (1 - r ^ 2)))) := by
        rcases le_or_gt ((q ^ 2 - p * q * r + p ^ 2) * (1 - r ^ 2) - r * (r * (1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r) + p * q * (1 - r ^ 2))) 0 with z | z
        · have b' : 0 < β := by
            by_contra n; have : β = 0 := by linarith
            rw [this] at yx; have := mul_neg_of_neg_of_pos g t0; linarith
          have := mul_nonneg_of_nonpos_of_nonpos g.le (mul_nonpos_of_nonneg_of_nonpos M0.le z)
          have : 0 < (1 - r ^ 2) ^ 2 * (β * (q * r - p)) := by positivity
          linarith
        · have w1 := mul_pos z h2
          have w2 : 0 ≤ β * ((q * r - p) * (1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r)) := mul_nonneg b (mul_pos e0 D0).le
          linarith
      have a3 := mul_pos t0 k
      have M2 : 0 < (1 - r ^ 2) ^ 2 := by positivity
      refine (mul_pos_iff_of_pos_left M2).1 ?_
      have a1' := mul_pos M0 a1; have a2' := mul_pos M0 a2
      linarith
  · have g : 0 < γ := by
      by_contra n
      have := mul_neg_of_neg_of_pos b s0; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 n) t0.le; linarith
    have l0 : 0 < q * (q * (1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r) + p * r * (1 - q ^ 2)) := by positivity
    have a1 := mul_pos M0 (mul_pos l0 yx)
    have a1 := mul_pos N0 (mul_pos l0 yx)
    have a2 := mul_pos N0 (mul_pos (mul_pos t0 e0) h1)
    have k : 0 < (1 - q ^ 2) ^ 2 * (γ * (r * (q - p * r))) + β * ((1 - q ^ 2) * (r ^ 2 * (1 - q ^ 2) - q * (q * (1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r) + p * r * (1 - q ^ 2)))) := by
      rcases le_or_gt (r ^ 2 * (1 - q ^ 2) - q * (q * (1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r) + p * r * (1 - q ^ 2))) 0 with z | z
      · have := mul_nonneg_of_nonpos_of_nonpos b.le (mul_nonpos_of_nonneg_of_nonpos N0.le z)
        have : 0 < (1 - q ^ 2) ^ 2 * (γ * (r * (q - p * r))) := by positivity
        linarith
      · have w1 := mul_pos z h1
        have w2 : 0 ≤ γ * (q * (r - p * q) * (1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r)) := by positivity
        linarith
    have a3 := mul_pos s0 k
    have N2 : 0 < (1 - q ^ 2) ^ 2 := by positivity
    refine (mul_pos_iff_of_pos_left N2).1 ?_
    linarith

/-- **064zf, section 3**: five letters.  `x = m P_A B + n P_A C`, `y = m' P_B A + n' P_B C` with positive coefficients, `β = B x`, `α = A y`; `F₃`, `F₅` in the same scales. -/
theorem five {p q r m n m' n' α β : ℝ} (p0 : 0 < p) (q0 : 0 < q) (r0 : 0 < r) (p1 : p < 1) (D0 : 0 < 1 - p ^ 2 - q ^ 2 - r ^ 2 - 2 * p * q * r) (m0 : 0 < m) (n0 : 0 < n) (m0' : 0 < m') (n0' : 0 < n')
    (hβ : β = m * (1 - p ^ 2) - n * (r + p * q)) (hα : α = m' * (1 - p ^ 2) - n' * (q + p * r)) (same : 0 < β * α) {F3 F5 : ℝ}
    (h3 : (1 - p ^ 2) ^ 2 * F3 = (1 - p ^ 2 - q ^ 2 - r ^ 2 - 2 * p * q * r) * ((q ^ 2 + r ^ 2 + 2 * p * q * r) * (n * n') + β * (r + p * q) * n' + α * (q + p * r) * n) + α * β * (p * (1 - p ^ 2) - (r + p * q) * (q + p * r)))
    (h5 : (1 - p ^ 2) ^ 2 * F5 = (1 - p ^ 2 - q ^ 2 - r ^ 2 - 2 * p * q * r) * ((q ^ 2 + r ^ 2 + 2 * p * q * r) * (n * n') + p * (β * (q + p * r) * n' + α * (r + p * q) * n)) + p ^ 2 * (α * β * (p * (1 - p ^ 2) - (r + p * q) * (q + p * r))))
    (F : 0 < F3) : 0 < F5 := by
  have k0 : 0 < 1 - p ^ 2 := by nlinarith
  have k2 : 0 < (1 - p ^ 2) ^ 2 := by positivity
  refine (mul_pos_iff_of_pos_left k2).1 ?_
  have F' := mul_pos k2 F
  generalize hD : 1 - p ^ 2 - q ^ 2 - r ^ 2 - 2 * p * q * r = D at *
  rcases lt_or_ge 0 β with b | b
  · have a : 0 < α := (mul_pos_iff_of_pos_left b).1 same
    have e : (1 - p ^ 2) ^ 2 * F5 = p ^ 2 * ((1 - p ^ 2) ^ 2 * F3) + D * ((1 - p ^ 2) * ((q ^ 2 + r ^ 2 + 2 * p * q * r) * (n * n')) + p * (1 - p ^ 2) * (β * n' * q + α * n * r)) := by rw [h3, h5]; ring
    rw [e]; positivity
  · have b : β < 0 := lt_of_le_of_ne b (left_ne_zero_of_mul same.ne')
    have a : α < 0 := by by_contra n; have := mul_nonpos_of_nonpos_of_nonneg b.le (not_lt.1 n); linarith
    have e : (1 - p ^ 2) ^ 2 * F5 = (1 - p ^ 2) ^ 2 * F3 + (1 - p ^ 2) * (D * (-β * n' * r + -α * n * q) - (-α) * (-β) * (p * (1 - p ^ 2) - (r + p * q) * (q + p * r))) := by rw [h3, h5]; ring
    have b1 : -β ≤ n * (r + p * q) := by have := mul_pos m0 k0; linarith
    have a1 : -α ≤ n' * (q + p * r) := by have := mul_pos m0' k0; linarith
    have b0 : 0 < -β := by linarith
    have a0 : 0 < -α := by linarith
    generalize -β = B at *; generalize -α = A at *
    have L0 : 0 < (r + p * q) * (q + p * r) := by positivity
    have up : p * (1 - p ^ 2) - (r + p * q) * (q + p * r) ≤ p * D := by
      rw [← hD]; have : 0 ≤ q * r * (1 - p ^ 2) := by positivity
      linarith
    have key : p * (A * B) ≤ B * n' * r + A * n * q := by
      refine le_of_mul_le_mul_left ?_ L0
      have c1 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ A * ((q + p * r) * q))
      have c2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ B * ((r + p * q) * r))
      have c3 : p * ((r + p * q) * (q + p * r)) ≤ (r + p * q) * r + (q + p * r) * q := by
        have : 0 ≤ (1 - p ^ 2) * (q ^ 2 + r ^ 2 + p * q * r) := by positivity
        linarith
      have c4 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ A * B)
      linarith
    have k1 := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ A * B)
    have k3 := mul_le_mul_of_nonneg_left key D0.le
    have k4 : 0 ≤ (1 - p ^ 2) * (D * (B * n' * r + A * n * q) - A * B * (p * (1 - p ^ 2) - (r + p * q) * (q + p * r))) := mul_nonneg k0.le (by linarith)
    rw [e]; linarith

end ThreeProjections
