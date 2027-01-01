import TwoUses.Statement

/-! # The inequality with free parameters (088d, section 1) and its symmetric form (section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles

namespace TwoUses

/-- The minimisation, in one coordinate. -/
theorem branch_scalar {M p a b U Z : ℝ} (hM : 1 / 4 < M) :
    (p - M * p ^ 2 / (4 * M - 1)) * U ^ 2 + (1 - 2 * M) * p / (4 * M - 1) * (U * Z) - M / (4 * M - 1) * Z ^ 2 ≤
      a ^ 2 + a * b + M * b ^ 2 - a * (Z + p * U) - b * (p * U) + p * U ^ 2 := by
  have R : 0 < 4 * M - 1 := by linarith
  have R' : 4 * M - 1 ≠ 0 := R.ne'
  obtain ⟨c, hc⟩ : ∃ c, c = (p * U - Z) / (4 * M - 1) := ⟨_, rfl⟩
  have h : c * (4 * M - 1) = p * U - Z := by rw [hc, div_mul_cancel₀ _ R']
  have e : (p - M * p ^ 2 / (4 * M - 1)) * U ^ 2 + (1 - 2 * M) * p / (4 * M - 1) * (U * Z) - M / (4 * M - 1) * Z ^ 2 =
      p * U ^ 2 - ((p * U - 2 * M * c) * (Z + p * U) + c * (p * U)) / 2 := by
    rw [hc]; generalize hT : 4 * M - 1 = T at *
    obtain rfl : M = (T + 1) / 4 := by linarith
    field_simp; ring
  have f : a ^ 2 + a * b + M * b ^ 2 - a * (Z + p * U) - b * (p * U) + p * U ^ 2 - (p * U ^ 2 - ((p * U - 2 * M * c) * (Z + p * U) + c * (p * U)) / 2) =
      (a - (p * U - 2 * M * c) + (b - c) / 2) ^ 2 + (4 * M - 1) / 4 * (b - c) ^ 2 := by linear_combination (-a + (p * U - 2 * M * c) / 2) * h
  have := add_nonneg (sq_nonneg (a - (p * U - 2 * M * c) + (b - c) / 2)) (mul_nonneg (by linarith : 0 ≤ (4 * M - 1) / 4) (sq_nonneg (b - c)))
  linarith

/-- The minimisation for vectors. -/
theorem branch_vector {M p : ℝ} {a b U Z : E} (hM : 1 / 4 < M) (h1 : ⟪a, a⟫_ℝ = ⟪a, Z⟫_ℝ) (h2 : ⟪a, b⟫_ℝ = 0) (h3 : ⟪U, U⟫_ℝ = ⟪a, U⟫_ℝ + ⟪b, U⟫_ℝ) :
    (p - M * p ^ 2 / (4 * M - 1)) * ⟪U, U⟫_ℝ + (1 - 2 * M) * p / (4 * M - 1) * ⟪U, Z⟫_ℝ - M / (4 * M - 1) * ⟪Z, Z⟫_ℝ ≤ M * ⟪b, b⟫_ℝ := by
  have k := fun i => branch_scalar (p := p) (a := a i) (b := b i) (U := U i) (Z := Z i) hM
  have k0 := k 0; have k1 := k 1; have k2 := k 2
  rw [inner_eq, inner_eq] at h1
  rw [inner_eq] at h2
  rw [inner_eq, inner_eq, inner_eq] at h3
  simp only [inner_eq]
  generalize p - M * p ^ 2 / (4 * M - 1) = α at *
  generalize (1 - 2 * M) * p / (4 * M - 1) = β at *
  generalize M / (4 * M - 1) = γ at *
  have h3' : p * (U 0 * U 0 + U 1 * U 1 + U 2 * U 2) = p * (a 0 * U 0 + a 1 * U 1 + a 2 * U 2 + (b 0 * U 0 + b 1 * U 1 + b 2 * U 2)) := by rw [h3]
  nlinarith [k0, k1, k2, h1, h2, h3']

/-- One branch: a base `f = (n, v, y)`, a ray `s ⟂ y`, and `Z = r A + (1 - r) h` with `A` the projection of `h` to the plane at a right angle to `x ⟂ n`. -/
theorem branch {M p r : ℝ} {h x s : E} {f : Fin 3 → E} (hM : 1 / 4 < M) (hf : Orthonormal ℝ f) (ns : ‖s‖ = 1)
    (xn : ⟪x, f 0⟫_ℝ = 0) (ys : ⟪f 2, s⟫_ℝ = 0) :
    (p - M * p ^ 2 / (4 * M - 1)) * ⟪h, s⟫_ℝ ^ 2 + (1 - 2 * M) * p / (4 * M - 1) * (⟪h, s⟫_ℝ * ⟪s, h - (r * ⟪h, x⟫_ℝ) • x⟫_ℝ)
      - M / (4 * M - 1) * ⟪h - (r * ⟪h, x⟫_ℝ) • x, h - (r * ⟪h, x⟫_ℝ) • x⟫_ℝ ≤ M * ⟪h, f 1⟫_ℝ ^ 2 := by
  have f0 := inner_self_one (hf.1 0); have f1 := inner_self_one (hf.1 1)
  have f01 : ⟪f 0, f 1⟫_ℝ = 0 := hf.2 (by decide)
  have ss := inner_self_one ns
  have e := (frame_of hf).inner h s
  have ys' : ⟪s, f 2⟫_ℝ = 0 := by rw [real_inner_comm]; exact ys
  rw [ys', mul_zero, add_zero] at e
  have xn' : ⟪f 0, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact xn
  have := branch_vector (M := M) (p := p) (a := ⟪h, f 0⟫_ℝ • f 0) (b := ⟪h, f 1⟫_ℝ • f 1) (U := ⟪h, s⟫_ℝ • s) (Z := h - (r * ⟪h, x⟫_ℝ) • x) hM
    (by rw [inner_sub_right]; simp only [real_inner_smul_left, real_inner_smul_right, f0, xn', real_inner_comm h (f 0)]; ring)
    (by simp only [real_inner_smul_left, real_inner_smul_right, f01]; ring)
    (by simp only [real_inner_smul_left, real_inner_smul_right, ss, real_inner_comm s (f 0), real_inner_comm s (f 1)]; linear_combination ⟪h, s⟫_ℝ * e)
  simp only [real_inner_smul_left, real_inner_smul_right, ss, f1, mul_one] at this
  rw [sq ⟪h, s⟫_ℝ, sq ⟪h, f 1⟫_ℝ]
  exact this

variable {h x : E} {f g e : Fin 3 → E}

/-- **Inequality (1) of 088d**, with `‖Z‖²` and `(h - W)·Z` written out. -/
theorem ineq_one (C : Config h x f g e) {M : ℝ} (hM : 1 / 4 < M) (p r : ℝ) :
    (p - M * p ^ 2 / (4 * M - 1)) * (1 - ⟪h, e 2⟫_ℝ ^ 2)
      + (1 - 2 * M) * p / (4 * M - 1) * (1 - r * ⟪h, x⟫_ℝ ^ 2 - ⟪h, e 2⟫_ℝ ^ 2 + r * (⟪h, x⟫_ℝ * ⟪h, e 2⟫_ℝ * ⟪x, e 2⟫_ℝ))
      - 2 * M / (4 * M - 1) * ((1 - r) ^ 2 + r * (2 - r) * (1 - ⟪h, x⟫_ℝ ^ 2)) ≤ M * (⟪h, f 1⟫_ℝ ^ 2 + ⟪h, g 1⟫_ℝ ^ 2) := by
  have b1 := branch (M := M) (p := p) (r := r) (h := h) hM C.hf (C.he.1 0) C.xn C.yu
  have b2 := branch (M := M) (p := p) (r := r) (h := h) hM C.hg (C.he.1 1) C.xn' C.yu'
  have s := unit_sq (frame_of C.he) C.nh
  have t := (frame_of C.he).inner h x
  have hh := inner_self_one C.nh; have xx := inner_self_one C.nx
  have zz : ⟪h - (r * ⟪h, x⟫_ℝ) • x, h - (r * ⟪h, x⟫_ℝ) • x⟫_ℝ = (1 - r) ^ 2 + r * (2 - r) * (1 - ⟪h, x⟫_ℝ ^ 2) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right, hh, xx, real_inner_comm h x]; ring
  have sz : ∀ i, ⟪e i, h - (r * ⟪h, x⟫_ℝ) • x⟫_ℝ = ⟪h, e i⟫_ℝ - r * ⟪h, x⟫_ℝ * ⟪x, e i⟫_ℝ := fun i => by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm h (e i), real_inner_comm x (e i)]
  rw [zz, sz] at b1 b2
  have q : ⟪h, e 0⟫_ℝ * (⟪h, e 0⟫_ℝ - r * ⟪h, x⟫_ℝ * ⟪x, e 0⟫_ℝ) + ⟪h, e 1⟫_ℝ * (⟪h, e 1⟫_ℝ - r * ⟪h, x⟫_ℝ * ⟪x, e 1⟫_ℝ) =
      1 - r * ⟪h, x⟫_ℝ ^ 2 - ⟪h, e 2⟫_ℝ ^ 2 + r * (⟪h, x⟫_ℝ * ⟪h, e 2⟫_ℝ * ⟪x, e 2⟫_ℝ) := by
    linear_combination s + r * ⟪h, x⟫_ℝ * t
  have s' : 1 - ⟪h, e 2⟫_ℝ ^ 2 = ⟪h, e 0⟫_ℝ ^ 2 + ⟪h, e 1⟫_ℝ ^ 2 := by linarith
  rw [← q, s', mul_div_assoc 2 M]
  linarith

/-- **The variant**: if `x ⟂ w`, the maximum of `(1 - c(x))/2`, `c(v₁)`, `c(v₂)` is at least 2/13. -/
theorem variant (C : Config h x f g e) (xw : ⟪x, e 2⟫_ℝ = 0) {d : ℝ} (d1 : 1 - ⟪h, x⟫_ℝ ^ 2 ≤ 2 * d) (d2 : ⟪h, f 1⟫_ℝ ^ 2 ≤ d) (d3 : ⟪h, g 1⟫_ℝ ^ 2 ≤ d) :
    2 / 13 ≤ d := by
  have k := ineq_one C (M := 3 / 4) (by norm_num) (4 / 3) 1
  rw [xw] at k
  have := MissedAngles.height_le C.nx (C.he.1 2) C.nh xw
  norm_num at k
  linarith

/-- **Section 3**: for `β ≤ 0 ≤ r` the right side of (1) is at least its value for opposite components of `A` and `W`. -/
theorem ineq_four (C : Config h x f g e) {M : ℝ} (hM : 1 / 4 < M) {p r : ℝ} (hβ : (1 - 2 * M) * p / (4 * M - 1) ≤ 0) (r0 : 0 ≤ r) :
    (p - M * p ^ 2 / (4 * M - 1) + (1 - 2 * M) * p / (4 * M - 1) * (1 - r + r * (1 - ⟪h, x⟫_ℝ ^ 2))) * (1 - ⟪h, e 2⟫_ℝ ^ 2)
      + (1 - 2 * M) * p / (4 * M - 1) * r * √((1 - ⟪h, x⟫_ℝ ^ 2) * (1 - (1 - ⟪h, x⟫_ℝ ^ 2)) * (⟪h, e 2⟫_ℝ ^ 2 * (1 - ⟪h, e 2⟫_ℝ ^ 2)))
      - 2 * M / (4 * M - 1) * ((1 - r) ^ 2 + r * (2 - r) * (1 - ⟪h, x⟫_ℝ ^ 2)) ≤ M * (⟪h, f 1⟫_ℝ ^ 2 + ⟪h, g 1⟫_ℝ ^ 2) := by
  refine le_trans ?_ (ineq_one C hM p r)
  have gr := gram h x (e 2) C.nh C.nx (C.he.1 2)
  have b : ⟪h, x⟫_ℝ * ⟪h, e 2⟫_ℝ * (⟪x, e 2⟫_ℝ - ⟪h, x⟫_ℝ * ⟪h, e 2⟫_ℝ) ≤
      √((1 - ⟪h, x⟫_ℝ ^ 2) * (1 - (1 - ⟪h, x⟫_ℝ ^ 2)) * (⟪h, e 2⟫_ℝ ^ 2 * (1 - ⟪h, e 2⟫_ℝ ^ 2))) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (⟪x, e 2⟫_ℝ - ⟪h, x⟫_ℝ * ⟪h, e 2⟫_ℝ) ^ 2 ≤ (1 - ⟪h, x⟫_ℝ ^ 2) * (1 - ⟪h, e 2⟫_ℝ ^ 2) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg (⟪h, x⟫_ℝ * ⟪h, e 2⟫_ℝ))
    nlinarith
  have := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left b r0) hβ
  nlinarith

end TwoUses
