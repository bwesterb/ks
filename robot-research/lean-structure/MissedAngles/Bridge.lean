import MissedAngles.Energy

/-! # Two perpendicular choices with a common blocker (088b, section 1) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles

namespace MissedAngles

variable {f g : Fin 3 → E} {x h : E}

/-- **088b, section 1, the geometry.**  Bases `f = (y,u,v)` and `g = (z,u',w)` with `y ⟂ z`, and `x ⟂ u, u'`.  With `P = 1 - c(x)`, `Q = c(v) + c(w)` and `n` the third axis:
the unnormalised projections add up to `x + γ n`, `γ = x · n`. -/
theorem bridge_raw (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (yz : ⟪f 0, g 0⟫_ℝ = 0) (nx : ‖x‖ = 1) (nh : ‖h‖ = 1) (h1 : ⟪x, f 1⟫_ℝ = 0) (h2 : ⟪x, g 1⟫_ℝ = 0) :
    ∃ γ X k : ℝ, γ ^ 2 ≤ 1 ∧ (1 + γ ^ 2) * ⟪h, x⟫_ℝ = X - γ * k ∧ X ^ 2 ≤ (1 + γ ^ 2) * (⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2) ∧ k ^ 2 ≤ (1 - γ ^ 2) * (1 - ⟪h, x⟫_ℝ ^ 2) := by
  have F := frame_cr (hf.1 0) (hg.1 0) yz
  generalize cr (f 0) (g 0) = n at *
  have A := frame_of hf; have B := frame_of hg
  have ux := unit_sq F nx; have ax := unit_sq A nx; have bx := unit_sq B nx
  have hx := F.inner h x; have ha := A.inner h x; have hb := B.inner h x
  rw [h1] at ax ha; rw [h2] at bx hb
  have gr := gram h x n nh nx F.2.2.1
  refine ⟨⟪x, n⟫_ℝ, ⟪h, x⟫_ℝ + ⟪x, n⟫_ℝ * ⟪h, n⟫_ℝ, ⟪h, n⟫_ℝ - ⟪x, n⟫_ℝ * ⟪h, x⟫_ℝ, by nlinarith [sq_nonneg ⟪x, f 0⟫_ℝ, sq_nonneg ⟪x, g 0⟫_ℝ], by ring, ?_, by nlinarith⟩
  have e : ⟪h, x⟫_ℝ + ⟪x, n⟫_ℝ * ⟪h, n⟫_ℝ = ⟪x, f 2⟫_ℝ * ⟪h, f 2⟫_ℝ + ⟪x, g 2⟫_ℝ * ⟪h, g 2⟫_ℝ := by linear_combination ha + hb - hx
  have e' : 1 + ⟪x, n⟫_ℝ ^ 2 = ⟪x, f 2⟫_ℝ ^ 2 + ⟪x, g 2⟫_ℝ ^ 2 := by linear_combination ux - ax - bx
  rw [e, e']
  nlinarith [sq_nonneg (⟪x, f 2⟫_ℝ * ⟪h, g 2⟫_ℝ - ⟪x, g 2⟫_ℝ * ⟪h, f 2⟫_ℝ)]

/-- **Formula (1) of 088b with weights**: if `t(1-2t)/a + (1-t)/b ≤ 1` for all `t` (here `t = G/(1+G)`), then `1 ≤ (1+a) P + b Q`. -/
theorem bridge_linear (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (yz : ⟪f 0, g 0⟫_ℝ = 0) (nx : ‖x‖ = 1) (nh : ‖h‖ = 1) (h1 : ⟪x, f 1⟫_ℝ = 0) (h2 : ⟪x, g 1⟫_ℝ = 0)
    {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : ∀ G : ℝ, 0 ≤ G → G ≤ 1 → (1 + G) / b + G * (1 - G) / a ≤ (1 + G) ^ 2) :
    1 ≤ (1 + a) * (1 - ⟪h, x⟫_ℝ ^ 2) + b * (⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2) := by
  obtain ⟨γ, X, k, g1, e, hX, hk⟩ := bridge_raw hf hg yz nx nh h1 h2
  have Q0 : 0 ≤ ⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2 := by positivity
  have P0 : 0 ≤ 1 - ⟪h, x⟫_ℝ ^ 2 := by
    have := abs_real_inner_le_norm h x
    rw [nh, nx, one_mul] at this
    have := (sq_le_one_iff_abs_le_one _).2 this
    linarith
  generalize ⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2 = Q at *
  generalize hP : 1 - ⟪h, x⟫_ℝ ^ 2 = P at *
  generalize ⟪h, x⟫_ℝ = c at *
  have cond := ab (γ ^ 2) (sq_nonneg _) g1
  have G0 := sq_nonneg γ
  set U := (1 + γ ^ 2) / b with hU
  set W := γ ^ 2 * (1 - γ ^ 2) / a with hW
  have U0 : 0 < U := by positivity
  have W0 : 0 ≤ W := div_nonneg (mul_nonneg G0 (by linarith)) a0.le
  have eU : 1 + γ ^ 2 = b * U := by rw [hU]; field_simp
  have eW : γ ^ 2 * (1 - γ ^ 2) = a * W := by rw [hW]; field_simp
  have main : (X - γ * k) ^ 2 ≤ (U + W) * (a * P + b * Q) := by
    have q1 : X ^ 2 ≤ U * (b * Q) := by rw [eU] at hX; linarith
    have q2 : γ ^ 2 * k ^ 2 ≤ W * (a * P) := by
      have := mul_le_mul_of_nonneg_left hk G0
      have e2 : γ ^ 2 * ((1 - γ ^ 2) * P) = a * W * P := by rw [← eW]; ring
      rw [e2] at this; linarith
    have bq : 0 ≤ b * Q := by positivity
    have ap : 0 ≤ a * P := by positivity
    -- `(X - γk)² ≤ (√(U bQ) + √(W aP))² ≤ (U + W)(aP + bQ)`
    have cross : -(2 * (X * (γ * k))) ≤ W * (b * Q) + U * (a * P) := by
      have s : (X * (γ * k)) ^ 2 ≤ (W * (b * Q)) * (U * (a * P)) := by
        have := mul_le_mul q1 q2 (by positivity) (by positivity)
        calc (X * (γ * k)) ^ 2 = X ^ 2 * (γ ^ 2 * k ^ 2) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have s1 : 0 ≤ W * (b * Q) := by positivity
      have s2 : 0 ≤ U * (a * P) := by positivity
      generalize W * (b * Q) = s3 at *; generalize U * (a * P) = s4 at *
      generalize X * (γ * k) = s5 at *
      have : (2 * s5) ^ 2 ≤ (s3 + s4) ^ 2 := by nlinarith [sq_nonneg (s3 - s4)]
      have := abs_le_of_sq_le_sq this (by positivity)
      linarith [(abs_le.1 this).1]
    have : (X - γ * k) ^ 2 = X ^ 2 + γ ^ 2 * k ^ 2 + -(2 * (X * (γ * k))) := by ring
    rw [this]; linarith
  rw [← e] at main
  have pos : 0 < (1 + γ ^ 2) ^ 2 := by positivity
  have r0 : 0 ≤ a * P + b * Q := by positivity
  have fin : (1 + γ ^ 2) ^ 2 * c ^ 2 ≤ (1 + γ ^ 2) ^ 2 * (a * P + b * Q) := by
    have := mul_le_mul_of_nonneg_right cond r0
    nlinarith
  have := le_of_mul_le_mul_left fin pos
  linarith

/-- The three pairs of weights that are used. -/
theorem weights_one (G : ℝ) (h0 : 0 ≤ G) (h1 : G ≤ 1) : (1 + G) / 1.078 + G * (1 - G) / 0.5 ≤ (1 + G) ^ 2 := by
  rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (G - 0.155)]

theorem weights_two (G : ℝ) (h0 : 0 ≤ G) (h1 : G ≤ 1) : (1 + G) / 1.3254 + G * (1 - G) / 0.303 ≤ (1 + G) ^ 2 := by
  rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (G - 0.2391)]

/-- **Formula (3) of 088b**: `P + Q ≥ 3 - √5`. -/
theorem bridge_sum (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (yz : ⟪f 0, g 0⟫_ℝ = 0) (nx : ‖x‖ = 1) (nh : ‖h‖ = 1) (h1 : ⟪x, f 1⟫_ℝ = 0) (h2 : ⟪x, g 1⟫_ℝ = 0) :
    3 - √5 ≤ 1 - ⟪h, x⟫_ℝ ^ 2 + (⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2) := by
  obtain ⟨f1, f2⟩ := s5_bounds
  have f3 := s5
  have k := bridge_linear hf hg yz nx nh h1 h2 (a := (√5 - 1) / 4) (b := (3 + √5) / 4) (by linarith) (by linarith) (by
    intro G G0 G1
    have n1 : (√5 - 1) / 4 ≠ 0 := by linarith
    have n2 : (3 + √5) / 4 ≠ 0 := by linarith
    have e1 : ∀ z : ℝ, z / ((√5 - 1) / 4) = z * (√5 + 1) := fun z => by rw [div_eq_iff n1]; linear_combination (-z / 4) * f3
    have e2 : ∀ z : ℝ, z / ((3 + √5) / 4) = z * (3 - √5) := fun z => by rw [div_eq_iff n2]; linear_combination (z / 4) * f3
    rw [e1, e2]
    -- the difference is a square
    have : (1 + G) ^ 2 - ((1 + G) * (3 - √5) + G * (1 - G) * (√5 + 1)) = (√5 + 2) * (G - (√5 - 2)) ^ 2 := by
      linear_combination (2 * G + 2 - √5) * f3
    nlinarith [mul_nonneg (by linarith : 0 ≤ √5 + 2) (sq_nonneg (G - (√5 - 2)))])
  have e : 1 + (√5 - 1) / 4 = (3 + √5) / 4 := by ring
  rw [e, ← mul_add] at k
  have := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ 3 - √5)
  have e3 : (3 - √5) * ((3 + √5) / 4 * (1 - ⟪h, x⟫_ℝ ^ 2 + (⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2))) = 1 - ⟪h, x⟫_ℝ ^ 2 + (⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2) := by
    linear_combination (-(1 - ⟪h, x⟫_ℝ ^ 2 + (⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2)) / 4) * f3
  linarith

end MissedAngles
