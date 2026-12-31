import RepeatedSupports.Statement
import TwoBaseMatrix.Main
import NoMatchingPartition.Main

/-! # The exact contact test with a repeated support (049zl, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles ForcedProjections TwoBaseMatrix

namespace RepeatedSupports

/-! ### Real numbers -/

/-- The right side of (2). -/
def Phi (η R h₁ h₂ h₃ h₄ : ℝ) : ℝ := h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2 + h₄ ^ 2 + (η ^ 2 - 1) * h₂ * h₃ + 2 * R * (h₂ - h₃) * h₄

/-- The completed squares, for `η < 3`, on the cone. -/
theorem squares {η R h₁ h₂ h₃ h₄ : ℝ} (hη : η ^ 2 < 9) (hc : h₁ * h₄ = η * (h₂ * h₃)) : Phi η R h₁ h₂ h₃ h₄ =
    (h₁ + η / 3 * h₄) ^ 2 + (η ^ 2 / 12 + 1 / 4) * (h₂ + h₃) ^ 2 + (9 - η ^ 2) / 12 * (h₂ - h₃ + 12 * R / (9 - η ^ 2) * h₄) ^ 2
      + ((9 - η ^ 2) / 9 - 12 * R ^ 2 / (9 - η ^ 2)) * h₄ ^ 2 := by
  have d : 9 - η ^ 2 ≠ 0 := by linarith
  unfold Phi
  field_simp
  linear_combination (-(2592 * η * (9 - η ^ 2))) * hc

theorem s3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem s3p : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)

/-- If (1) fails the form is positive on the cone. -/
theorem phi_pos {η R h₁ h₂ h₃ h₄ : ℝ} (h : η ^ 2 + 6 * √3 * |R| < 9) (hc : h₁ * h₄ = η * (h₂ * h₃)) (h0 : ¬(h₁ = 0 ∧ h₂ = 0 ∧ h₃ = 0 ∧ h₄ = 0)) :
    0 < Phi η R h₁ h₂ h₃ h₄ := by
  have a0 := abs_nonneg R
  have w : 0 < 9 - η ^ 2 := by have := mul_nonneg s3p.le a0; linarith
  rw [squares (by linarith) hc]
  have k : 0 < (9 - η ^ 2) / 9 - 12 * R ^ 2 / (9 - η ^ 2) := by
    have h1 : (6 * √3 * |R|) ^ 2 < (9 - η ^ 2) ^ 2 := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, s3, sq_abs] at h1
    rw [sub_pos, div_lt_div_iff₀ w (by norm_num)]; linarith
  have e1 := sq_nonneg (h₁ + η / 3 * h₄)
  have e2 : 0 ≤ (η ^ 2 / 12 + 1 / 4) * (h₂ + h₃) ^ 2 := by positivity
  have e3 : 0 ≤ (9 - η ^ 2) / 12 * (h₂ - h₃ + 12 * R / (9 - η ^ 2) * h₄) ^ 2 := by positivity
  by_cases h4 : h₄ = 0
  · subst h4
    simp only [mul_zero, add_zero] at *
    by_contra hn
    have p1 : 0 < η ^ 2 / 12 + 1 / 4 := by positivity
    have z0 : 0 ≤ ((9 - η ^ 2) / 9 - 12 * R ^ 2 / (9 - η ^ 2)) * (0 : ℝ) ^ 2 := by simp
    have z1 : h₁ ^ 2 = 0 := by linarith
    have z2 : (η ^ 2 / 12 + 1 / 4) * (h₂ + h₃) ^ 2 = 0 := by linarith
    have z3 : (9 - η ^ 2) / 12 * (h₂ - h₃) ^ 2 = 0 := by linarith
    have z1 := pow_eq_zero_iff two_ne_zero |>.1 z1
    have z2 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 z2).resolve_left p1.ne')
    have z3 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 z3).resolve_left (by positivity))
    exact h0 ⟨z1, by linarith, by linarith, trivial⟩
  · have : 0 < ((9 - η ^ 2) / 9 - 12 * R ^ 2 / (9 - η ^ 2)) * h₄ ^ 2 := by positivity
    linarith

/-- The value at the best point, for the sign `e` of `R`. -/
theorem phi_best {η R e : ℝ} (he : e * R = |R|) (e2 : e ^ 2 = 1) :
    Phi η R (-η / 3) (-e / √3) (e / √3) 1 = 2 / 9 * (9 - η ^ 2 - 6 * √3 * |R|) := by
  have s := s3p.ne'
  rw [← he, Phi]
  field_simp
  have := s3
  linear_combination (243 - 81 * η ^ 2) * e2 + (27 * η ^ 2 - 81 + 108 * √3 * e * R) * this

/-- **Equality, `R ≠ 0`**: a zero on the cone is a multiple of the best point. -/
theorem phi_zero {η R e h₁ h₂ h₃ h₄ : ℝ} (h : η ^ 2 + 6 * √3 * |R| = 9) (hR : R ≠ 0) (he : e * R = |R|) (e2 : e ^ 2 = 1)
    (hc : h₁ * h₄ = η * (h₂ * h₃)) (h0 : Phi η R h₁ h₂ h₃ h₄ = 0) : h₂ = -e / √3 * h₄ ∧ h₃ = e / √3 * h₄ ∧ h₁ = -η / 3 * h₄ := by
  have a0 := abs_pos.2 hR
  have s := s3p
  have w : 0 < 9 - η ^ 2 := by have := mul_pos s a0; linarith
  rw [squares (by linarith) hc] at h0
  have k : (9 - η ^ 2) / 9 - 12 * R ^ 2 / (9 - η ^ 2) = 0 := by
    have h1 : (9 - η ^ 2) ^ 2 = 108 * R ^ 2 := by rw [show 9 - η ^ 2 = 6 * √3 * |R| by linarith, mul_pow, mul_pow, s3, sq_abs]; ring
    rw [sub_eq_zero, div_eq_div_iff (by norm_num) w.ne']; linarith
  rw [k, zero_mul, add_zero] at h0
  have p1 : 0 < η ^ 2 / 12 + 1 / 4 := by positivity
  have p2 : 0 < (9 - η ^ 2) / 12 := by positivity
  have e1 := sq_nonneg (h₁ + η / 3 * h₄)
  have q2 : 0 ≤ (η ^ 2 / 12 + 1 / 4) * (h₂ + h₃) ^ 2 := by positivity
  have q3 : 0 ≤ (9 - η ^ 2) / 12 * (h₂ - h₃ + 12 * R / (9 - η ^ 2) * h₄) ^ 2 := by positivity
  have z1 := pow_eq_zero_iff two_ne_zero |>.1 (show (h₁ + η / 3 * h₄) ^ 2 = 0 by linarith)
  have z2 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (show (η ^ 2 / 12 + 1 / 4) * (h₂ + h₃) ^ 2 = 0 by linarith)).resolve_left p1.ne')
  have z3 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1
    (show (9 - η ^ 2) / 12 * (h₂ - h₃ + 12 * R / (9 - η ^ 2) * h₄) ^ 2 = 0 by linarith)).resolve_left p2.ne')
  have q : 12 * R / (9 - η ^ 2) = 2 * (e / √3) := by
    have e' : R = e * |R| := by rw [← he, ← mul_assoc, ← sq, e2, one_mul]
    rw [show 9 - η ^ 2 = 6 * √3 * |R| by linarith]
    nth_rewrite 1 [e']
    field_simp; ring
  rw [q] at z3
  exact ⟨by rw [neg_div]; linarith, by linarith, by linarith⟩

/-- **Equality, `R = 0`** (then `η = 3`): two directions. -/
theorem phi_zero' {h₁ h₂ h₃ h₄ : ℝ} (hc : h₁ * h₄ = 3 * (h₂ * h₃)) (h0 : Phi 3 0 h₁ h₂ h₃ h₄ = 0) :
    (h₂ = -1 / √3 * h₄ ∧ h₃ = 1 / √3 * h₄ ∧ h₁ = -h₄) ∨ (h₂ = 1 / √3 * h₄ ∧ h₃ = -1 / √3 * h₄ ∧ h₁ = -h₄) := by
  have e : Phi 3 0 h₁ h₂ h₃ h₄ = (h₁ + h₄) ^ 2 + (h₂ + h₃) ^ 2 := by unfold Phi; linear_combination -2 * hc
  rw [e] at h0
  have z1 := pow_eq_zero_iff two_ne_zero |>.1 (show (h₁ + h₄) ^ 2 = 0 by linarith [sq_nonneg (h₁ + h₄), sq_nonneg (h₂ + h₃)])
  have z2 := pow_eq_zero_iff two_ne_zero |>.1 (show (h₂ + h₃) ^ 2 = 0 by linarith [sq_nonneg (h₁ + h₄), sq_nonneg (h₂ + h₃)])
  have s := s3p.ne'
  have k : (√3 * h₂) ^ 2 = h₄ ^ 2 := by
    rw [mul_pow, s3]; obtain rfl : h₁ = -h₄ := by linarith
    obtain rfl : h₃ = -h₂ := by linarith
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 k with k | k
  · have : h₂ = 1 / √3 * h₄ := by rw [← k]; field_simp
    exact Or.inr ⟨this, by rw [neg_div]; linarith, by linarith⟩
  · have : h₂ = -1 / √3 * h₄ := by rw [show h₄ = -(√3 * h₂) by linarith]; field_simp
    exact Or.inl ⟨this, by rw [neg_div] at this; linarith, by linarith⟩

/-! ### The bridge directions -/

variable {p q t : E}

/-- `x(a,b) = a² p + b² q + ab (p × q)/√(p·q)`. -/
noncomputable def bridge (p q : E) (a b : ℝ) : E := vec 1 1 (√⟪p, q⟫_ℝ)⁻¹ p q (cr p q) a b

theorem bridge_smul (l a b : ℝ) : bridge p q (l * a) (l * b) = l ^ 2 • bridge p q a b := by
  simp only [bridge, vec, smul_add, smul_smul]; congr 2 <;> ring_nf

/-- **Formula (2).** -/
theorem formula (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) (a b c d : ℝ) :
    ⟪bridge p q a b, bridge p t c d⟫_ℝ = Phi (eta p q t) (r p q t) (√⟪p, p⟫_ℝ * (a * c)) (√⟪p, t⟫_ℝ * (a * d)) (√⟪p, q⟫_ℝ * (b * c))
      (√⟪q, t⟫_ℝ * (b * d)) ∧
    √⟪p, p⟫_ℝ * (a * c) * (√⟪q, t⟫_ℝ * (b * d)) = eta p q t * (√⟪p, t⟫_ℝ * (a * d) * (√⟪p, q⟫_ℝ * (b * c))) := by
  have hN : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 (st_ne hA.ne').1
  have e : eta p q t = √⟪p, p⟫_ℝ * √⟪q, t⟫_ℝ / (√⟪p, q⟫_ℝ * √⟪p, t⟫_ℝ) := by
    rw [eta, Real.sqrt_div (by positivity), Real.sqrt_mul hN.le, Real.sqrt_mul hA.le]
  have eR : r p q t = ⟪cr p q, t⟫_ℝ / (2 * (√⟪p, q⟫_ℝ * √⟪p, t⟫_ℝ * √⟪q, t⟫_ℝ)) := by
    rw [r, vol_eq, Real.sqrt_mul (mul_pos hA hB).le, Real.sqrt_mul hA.le]
  have v2 : ⟪q, cr p t⟫_ℝ = -⟪cr p q, t⟫_ℝ := by rw [inner_eq, inner_eq]; simp [cr]; ring
  have a2 := Real.sq_sqrt hA.le; have b2 := Real.sq_sqrt hB.le; have c2 := Real.sq_sqrt hC.le; have n2 := Real.sq_sqrt hN.le
  have a0 := Real.sqrt_pos.2 hA; have b0 := Real.sqrt_pos.2 hB; have c0 := Real.sqrt_pos.2 hC
  constructor
  · have ex : ⟪bridge p q a b, bridge p t c d⟫_ℝ = ⟪p, p⟫_ℝ * (a * c) ^ 2 + ⟪p, t⟫_ℝ * (a * d) ^ 2 + ⟪p, q⟫_ℝ * (b * c) ^ 2 + ⟪q, t⟫_ℝ * (b * d) ^ 2
        + (√⟪p, q⟫_ℝ)⁻¹ * (√⟪p, t⟫_ℝ)⁻¹ * (⟪p, p⟫_ℝ * ⟪q, t⟫_ℝ - ⟪p, t⟫_ℝ * ⟪p, q⟫_ℝ) * (a * b * c * d)
        + ⟪cr p q, t⟫_ℝ * ((√⟪p, q⟫_ℝ)⁻¹ * (a * b * d ^ 2) - (√⟪p, t⟫_ℝ)⁻¹ * (b ^ 2 * c * d)) := by
      simp only [bridge, vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_cr_cr, cr_l, inner_cr_left, v2,
        real_inner_comm p q]
      ring
    rw [ex, Phi, e, eR]
    generalize √⟪p, q⟫_ℝ = A at *; generalize √⟪p, t⟫_ℝ = B at *; generalize √⟪q, t⟫_ℝ = C at *; generalize √⟪p, p⟫_ℝ = N at *
    rw [← a2, ← b2, ← c2, ← n2]
    field_simp
  · rw [e]; field_simp

theorem fits_first (hA : 0 < ⟪p, q⟫_ℝ) (d : Different p q) : Fits' 1 1 (√⟪p, q⟫_ℝ)⁻¹ p q (cr p q) := fits_unit hA d

/-- The bridge directions of a solution. -/
theorem solution (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t) {f g : Fin 3 → E}
    (B : TwoBases p q p t f g) : ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) ∧ (∃ l : ℝ, f 0 = l • bridge p q a b) ∧
      (∃ l : ℝ, g 0 = l • bridge p t c d) ∧ ⟪bridge p q a b, bridge p t c d⟫_ℝ = 0 := by
  obtain ⟨a, b, hab, h1⟩ := (param_iff (fits_unit hA d1) (f 0)).1 ⟨B.f_ne 0, con_of_base B.f_ne B.f_orth B.pu B.qv⟩
  obtain ⟨c, d, hcd, h2⟩ := (param_iff (fits_unit hB d2) (g 0)).1 ⟨B.g_ne 0, con_of_base B.g_ne B.g_orth B.sw B.tz⟩
  refine ⟨a, b, c, d, hab, hcd, ?_, ?_, ?_⟩
  · rcases h1 with h | h
    exacts [⟨1, by rw [one_smul]; exact h⟩, ⟨-1, by rw [neg_one_smul]; exact h⟩]
  · rcases h2 with h | h
    exacts [⟨1, by rw [one_smul]; exact h⟩, ⟨-1, by rw [neg_one_smul]; exact h⟩]
  · have := B.xy
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at this <;> simpa [bridge] using this

/-- Two orthogonal bridge directions belong to a solution. -/
theorem realize (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t) {a b c d : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hcd : c ≠ 0 ∨ d ≠ 0) (o : ⟪bridge p q a b, bridge p t c d⟫_ℝ = 0) :
    ∃ f g, TwoBases p q p t f g ∧ f 0 = bridge p q a b ∧ g 0 = bridge p t c d := by
  obtain ⟨p0, q0⟩ := st_ne hA.ne'
  obtain ⟨-, t0⟩ := st_ne hB.ne'
  obtain ⟨x0, hx⟩ := (param_iff (fits_unit hA d1) (bridge p q a b)).2 ⟨a, b, hab, Or.inl rfl⟩
  obtain ⟨y0, hy⟩ := (param_iff (fits_unit hB d2) (bridge p t c d)).2 ⟨c, d, hcd, Or.inl rfl⟩
  obtain ⟨u, v, u0, v0, h1, h2, h3, h4, h5⟩ := base_of_con p0 q0 d1 x0 hx
  obtain ⟨w, z, w0, z0, k1, k2, k3, k4, k5⟩ := base_of_con p0 t0 d2 y0 hy
  exact ⟨![_, u, v], ![_, w, z], ⟨all_fin (P := fun a => a ≠ 0) x0 u0 v0, all_fin (P := fun a => a ≠ 0) y0 w0 z0, orth_fin h1 h2 h3,
    orth_fin k1 k2 k3, o, h4, h5, k4, k5⟩, rfl, rfl⟩

/-- **`q · t ≤ 0`** (with `p·q`, `p·t` positive): always possible; `x = q`, and `y` between `p` and `t`. -/
theorem obtuse (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : ⟪q, t⟫_ℝ ≤ 0) (d1 : Different p q) (d2 : Different p t) : Blocks p q p t := by
  rw [blocks_param (fits_unit hA d1) (fits_unit hB d2) (st_ne hA.ne').2 (st_ne hB.ne').2]
  by_contra hn
  have o : (1 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 := Or.inl one_ne_zero
  have o' : (0 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0 := Or.inr one_ne_zero
  have e1 : ⟪vec 1 1 (√⟪p, q⟫_ℝ)⁻¹ p q (cr p q) 0 1, vec 1 1 (√⟪p, t⟫_ℝ)⁻¹ p t (cr p t) 1 0⟫_ℝ = ⟪p, q⟫_ℝ := by
    simp [vec, real_inner_comm]
  have e2 : ⟪vec 1 1 (√⟪p, q⟫_ℝ)⁻¹ p q (cr p q) 0 1, vec 1 1 (√⟪p, t⟫_ℝ)⁻¹ p t (cr p t) 0 1⟫_ℝ = ⟪q, t⟫_ℝ := by simp [vec]
  rcases const_sign p q (cr p q) p t (cr p t) 1 1 (√⟪p, q⟫_ℝ)⁻¹ 1 1 (√⟪p, t⟫_ℝ)⁻¹ (fun a b c d h1 h2 h3 => hn ⟨a, b, c, d, h1, h2, h3⟩) with h | h
  · have := h 0 1 0 1 o' o'; rw [e2] at this; linarith
  · have := h 0 1 1 0 o' o; rw [e1] at this; linarith

/-- The parameters of the best point. -/
theorem best_value (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) {e : ℝ} (he : e * r p q t = |r p q t|) (e2 : e ^ 2 = 1) :
    ⟪bridge p q (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ) 1, bridge p t (e / √3 * √⟪q, t⟫_ℝ / √⟪p, q⟫_ℝ) 1⟫_ℝ =
      ⟪q, t⟫_ℝ * (2 / 9 * (9 - lhs p q t)) := by
  have hN : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 (st_ne hA.ne').1
  have a0 := (Real.sqrt_pos.2 hA).ne'; have b0 := (Real.sqrt_pos.2 hB).ne'; have c0 := (Real.sqrt_pos.2 hC).ne'
  have c2 := Real.sq_sqrt hC.le
  have s := s3p.ne'
  obtain ⟨h1, h2⟩ := formula hA hB hC (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ) 1 (e / √3 * √⟪q, t⟫_ℝ / √⟪p, q⟫_ℝ) 1
  have k2 : √⟪p, t⟫_ℝ * (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ * 1) = √⟪q, t⟫_ℝ * (-e / √3) := by field_simp
  have k3 : √⟪p, q⟫_ℝ * (1 * (e / √3 * √⟪q, t⟫_ℝ / √⟪p, q⟫_ℝ)) = √⟪q, t⟫_ℝ * (e / √3) := by field_simp
  have k4 : √⟪q, t⟫_ℝ * (1 * 1 : ℝ) = √⟪q, t⟫_ℝ * 1 := by ring
  rw [k2, k3, k4] at h1 h2
  have k1 : √⟪p, p⟫_ℝ * (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ * (e / √3 * √⟪q, t⟫_ℝ / √⟪p, q⟫_ℝ)) = √⟪q, t⟫_ℝ * (-eta p q t / 3) := by
    refine mul_right_cancel₀ (mul_ne_zero c0 one_ne_zero) (h2.trans ?_)
    have : (-e / √3) * (e / √3) = -1 / 3 := by
      rw [div_mul_div_comm, ← sq, s3]; linear_combination (-1 / 3) * e2
    linear_combination (eta p q t * √⟪q, t⟫_ℝ ^ 2) * this
  rw [k1] at h1
  rw [h1]
  have hom : ∀ η R l a b c d : ℝ, Phi η R (l * a) (l * b) (l * c) (l * d) = l ^ 2 * Phi η R a b c d := fun η R l a b c d => by unfold Phi; ring
  rw [hom, phi_best he e2, c2, lhs]; ring

/-- **The exact contact test, `q · t > 0`**: possible exactly when `η² + 6√3 |R| ≥ 9`. -/
theorem acute (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t) :
    Blocks p q p t ↔ 9 ≤ lhs p q t := by
  constructor
  · rintro ⟨f, g, B⟩
    by_contra hn
    obtain ⟨a, b, c, d, hab, hcd, -, -, o⟩ := solution hA hB hC d1 d2 B
    obtain ⟨h1, h2⟩ := formula hA hB hC a b c d
    have hN : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 (st_ne hA.ne').1
    have n0 := (Real.sqrt_pos.2 hN).ne'; have a0 := (Real.sqrt_pos.2 hA).ne'; have b0 := (Real.sqrt_pos.2 hB).ne'
    have c0 := (Real.sqrt_pos.2 hC).ne'
    have := phi_pos (R := r p q t) (not_le.1 hn) h2 (by
      rintro ⟨z1, z2, z3, z4⟩
      have z1 := (mul_eq_zero.1 z1).resolve_left n0; have z2 := (mul_eq_zero.1 z2).resolve_left b0
      have z3 := (mul_eq_zero.1 z3).resolve_left a0; have z4 := (mul_eq_zero.1 z4).resolve_left c0
      rcases hab with h | h <;> rcases hcd with h' | h'
      exacts [mul_ne_zero h h' z1, mul_ne_zero h h' z2, mul_ne_zero h h' z3, mul_ne_zero h h' z4])
    rw [← h1, o] at this
    exact lt_irrefl _ this
  · intro h
    obtain ⟨e, he1, he⟩ := sign_of (x := r p q t)
    have e2 : e ^ 2 = 1 := by rw [← sq_abs, he1, one_pow]
    have v := best_value hA hB hC he e2
    rw [blocks_param (fits_unit hA d1) (fits_unit hB d2) (st_ne hA.ne').2 (st_ne hB.ne').2]
    by_contra hn
    have o : (1 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 := Or.inl one_ne_zero
    rcases const_sign p q (cr p q) p t (cr p t) 1 1 (√⟪p, q⟫_ℝ)⁻¹ 1 1 (√⟪p, t⟫_ℝ)⁻¹ (fun a b c d h1 h2 h3 => hn ⟨a, b, c, d, h1, h2, h3⟩)
      with h' | h'
    · have h1 := h' (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ) 1 (e / √3 * √⟪q, t⟫_ℝ / √⟪p, q⟫_ℝ) 1 (Or.inr one_ne_zero) (Or.inr one_ne_zero)
      have h1 : 0 < ⟪q, t⟫_ℝ * (2 / 9 * (9 - lhs p q t)) := v ▸ h1
      have := mul_nonneg hC.le (sub_nonneg.2 h)
      linarith
    · have h1 := h' 1 0 1 0 o o
      have hN : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 (st_ne hA.ne').1
      have : ⟪vec 1 1 (√⟪p, q⟫_ℝ)⁻¹ p q (cr p q) 1 0, vec 1 1 (√⟪p, t⟫_ℝ)⁻¹ p t (cr p t) 1 0⟫_ℝ = ⟪p, p⟫_ℝ := by simp [vec]
      rw [this] at h1; linarith

/-- **The theorem of 049zl**, unit vectors not needed: `p·q > 0`, `p·t > 0`, `q·t ≠ 0`, `p, q` different, `p, t` different (`q = t` allowed). -/
theorem contact_test (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t) :
    (⟪q, t⟫_ℝ < 0 → Blocks p q p t) ∧ (0 < ⟪q, t⟫_ℝ → (Blocks p q p t ↔ 9 ≤ eta p q t ^ 2 + 6 * √3 * |r p q t|)) :=
  ⟨fun hC => obtuse hA hB hC.le d1 d2, fun hC => acute hA hB hC d1 d2⟩

/-! ### Equality -/

/-- From the parameters to the ray. -/
theorem same_ratio {a b a₀ κ₁ κ₂ m : ℝ} (hb : b ≠ 0) (k1 : κ₁ ≠ 0) (h : κ₁ * a = m * (κ₂ * b)) (e : a₀ = m * κ₂ / κ₁) (p q : E) :
    ∃ c : ℝ, bridge p q a b = c • bridge p q a₀ 1 := by
  refine ⟨b ^ 2, ?_⟩
  have : a = b * a₀ := by rw [e]; field_simp; linarith
  rw [← bridge_smul, mul_one, this]

/-- The parameters of a zero of the form. -/
theorem zero_params (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) {a b c d m m' k : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0)
    (h2 : √⟪p, t⟫_ℝ * (a * d) = m * (√⟪q, t⟫_ℝ * (b * d))) (h3 : √⟪p, q⟫_ℝ * (b * c) = m' * (√⟪q, t⟫_ℝ * (b * d)))
    (h1 : √⟪p, p⟫_ℝ * (a * c) = k * (√⟪q, t⟫_ℝ * (b * d))) :
    (∃ l : ℝ, bridge p q a b = l • bridge p q (m * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ) 1) ∧
      ∃ l : ℝ, bridge p t c d = l • bridge p t (m' * √⟪q, t⟫_ℝ / √⟪p, q⟫_ℝ) 1 := by
  have hN : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 (st_ne hA.ne').1
  have n0 := (Real.sqrt_pos.2 hN).ne'; have a0 := (Real.sqrt_pos.2 hA).ne'; have b0 := (Real.sqrt_pos.2 hB).ne'
  have bd : b ≠ 0 ∧ d ≠ 0 := by
    by_contra hn
    have z : b * d = 0 := by
      by_contra h; exact hn ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    rw [z, mul_zero, mul_zero] at h1 h2 h3
    have z1 := (mul_eq_zero.1 h1).resolve_left n0; have z2 := (mul_eq_zero.1 h2).resolve_left b0; have z3 := (mul_eq_zero.1 h3).resolve_left a0
    rcases hab with h | h <;> rcases hcd with h' | h'
    exacts [mul_ne_zero h h' z1, mul_ne_zero h h' z2, mul_ne_zero h h' z3, mul_ne_zero h h' z]
  exact ⟨same_ratio bd.1 b0 (mul_right_cancel₀ bd.2 (by linarith)) rfl p q, same_ratio bd.2 a0 (mul_right_cancel₀ bd.1 (by linarith)) rfl p t⟩

theorem on_trans {X Y Z : E} (h : ∃ l : ℝ, X = l • Y) (h' : ∃ l : ℝ, Y = l • Z) : ∃ l : ℝ, X = l • Z := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨a * b, by rw [smul_smul]⟩

/-- Equality in (1), `R ≠ 0`: the bridge directions of every solution, explicitly. -/
theorem equality_rays (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t)
    (h : eta p q t ^ 2 + 6 * √3 * |r p q t| = 9) (hR : r p q t ≠ 0) {e : ℝ} (he : e * r p q t = |r p q t|) (e2 : e ^ 2 = 1) {f g : Fin 3 → E}
    (B : TwoBases p q p t f g) : OnPair (bridge p q (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ) 1) (bridge p t (e / √3 * √⟪q, t⟫_ℝ / √⟪p, q⟫_ℝ) 1) f g := by
  obtain ⟨a, b, c, d, hab, hcd, k1, k2, o⟩ := solution hA hB hC d1 d2 B
  obtain ⟨h1, h2⟩ := formula hA hB hC a b c d
  obtain ⟨z2, z3, z1⟩ := phi_zero h hR he e2 h2 (by rw [← h1]; exact o)
  obtain ⟨m1, m2⟩ := zero_params hA hB hC hab hcd z2 z3 z1
  exact ⟨on_trans k1 m1, on_trans k2 m2⟩

/-- **Equality in (1), `R ≠ 0`: the pair of directions `x, y` is unique.** -/
theorem equality_one (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t)
    (h : eta p q t ^ 2 + 6 * √3 * |r p q t| = 9) (hR : r p q t ≠ 0) :
    ∃ X Y : E, X ≠ 0 ∧ Y ≠ 0 ∧ (∃ f g, TwoBases p q p t f g ∧ f 0 = X ∧ g 0 = Y) ∧ ∀ f g, TwoBases p q p t f g → OnPair X Y f g := by
  obtain ⟨e, he1, he⟩ := sign_of (x := r p q t)
  have e2 : e ^ 2 = 1 := by rw [← sq_abs, he1, one_pow]
  have v := best_value hA hB hC he e2
  rw [lhs, h, sub_self, mul_zero, mul_zero] at v
  obtain ⟨f, g, B, hf, hg⟩ := realize hA hB d1 d2 (Or.inr one_ne_zero) (Or.inr one_ne_zero) v
  refine ⟨_, _, hf ▸ B.f_ne 0, hg ▸ B.g_ne 0, ⟨f, g, B, hf, hg⟩, fun f' g' B' => equality_rays hA hB hC d1 d2 h hR he e2 B'⟩

/-- Different parameters give different rays. -/
theorem bridge_inj (hA : 0 < ⟪p, q⟫_ℝ) (d : Different p q) {a a' : ℝ} (h : a ≠ a') : Different (bridge p q a 1) (bridge p q a' 1) := fun c e => by
  have p0 := (st_ne hA.ne').1
  have s := (inv_pos.2 (Real.sqrt_pos.2 hA)).ne'
  have n := inner_self_ne_zero (𝕜 := ℝ).2 (cr_ne p0 d)
  have k := congrArg (fun v => ⟪cr p q, v⟫_ℝ) e
  simp only [bridge, vec, inner_add_right, real_inner_smul_right, cr_l, cr_r, mul_one, mul_zero, zero_add] at k
  have k1 : a' = c * a := by
    have : (√⟪p, q⟫_ℝ)⁻¹ * ⟪cr p q, cr p q⟫_ℝ * (a' - c * a) = 0 := by linear_combination k
    linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero s n)]
  have e' : (a' ^ 2 - c * a ^ 2) • p + (1 - c) • q = 0 := by
    have := sub_eq_zero.2 e
    simp only [bridge, vec, one_mul, mul_one, one_pow] at this
    rw [k1] at this ⊢
    rw [← this]; module
  have c1 : c = 1 := by linarith [(indep p0 d e').2]
  exact h (by rw [k1, c1, one_mul])

/-- **Equality in (1), `R = 0`: two pairs of directions**, different at both places, and no others. -/
theorem equality_two_pairs (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t)
    (h : eta p q t ^ 2 + 6 * √3 * |r p q t| = 9) (hR : r p q t = 0) :
    ∃ X Y X' Y' : E, Different X X' ∧ Different Y Y' ∧ (∃ f g, TwoBases p q p t f g ∧ f 0 = X ∧ g 0 = Y) ∧
      (∃ f g, TwoBases p q p t f g ∧ f 0 = X' ∧ g 0 = Y') ∧ ∀ f g, TwoBases p q p t f g → OnPair X Y f g ∨ OnPair X' Y' f g := by
  have h9 : lhs p q t = 9 := h
  have e3 : eta p q t = 3 := by
    rw [hR, abs_zero, mul_zero, add_zero] at h
    have : eta p q t ^ 2 = 3 ^ 2 := by linarith
    exact (pow_left_inj₀ (Real.sqrt_nonneg _) (by norm_num) two_ne_zero).1 this
  have v := best_value hA hB hC (e := 1) (by rw [hR]; simp) (by norm_num)
  have v' := best_value hA hB hC (e := -1) (by rw [hR]; simp) (by norm_num)
  rw [h9, sub_self, mul_zero, mul_zero] at v v'
  rw [neg_neg] at v'
  obtain ⟨f, g, B, hf, hg⟩ := realize hA hB d1 d2 (Or.inr one_ne_zero) (Or.inr one_ne_zero) v
  obtain ⟨f', g', B', hf', hg'⟩ := realize hA hB d1 d2 (Or.inr one_ne_zero) (Or.inr one_ne_zero) v'
  have a0 := Real.sqrt_pos.2 hA; have b0 := Real.sqrt_pos.2 hB; have c0 := Real.sqrt_pos.2 hC
  have s := s3p
  have ne : ∀ {k : ℝ}, 0 < k → -1 / √3 * √⟪q, t⟫_ℝ / k ≠ 1 / √3 * √⟪q, t⟫_ℝ / k := fun {k} k0 e => by
    have h1 : 0 < 1 / √3 * √⟪q, t⟫_ℝ / k := by positivity
    have h2 : -1 / √3 * √⟪q, t⟫_ℝ / k = -(1 / √3 * √⟪q, t⟫_ℝ / k) := by ring
    linarith
  refine ⟨_, _, _, _, bridge_inj hA d1 (ne b0), bridge_inj hB d2 (ne a0).symm, ⟨f, g, B, hf, hg⟩, ⟨f', g', B', hf', hg'⟩, fun f'' g'' B'' => ?_⟩
  obtain ⟨a, b, c, d, hab, hcd, k1, k2, o⟩ := solution hA hB hC d1 d2 B''
  obtain ⟨h1, h2⟩ := formula hA hB hC a b c d
  rw [e3, hR] at h1; rw [e3] at h2
  rcases phi_zero' h2 (by rw [← h1]; exact o) with ⟨z2, z3, z1⟩ | ⟨z2, z3, z1⟩
  · obtain ⟨m1, m2⟩ := zero_params hA hB hC hab hcd z2 z3 (k := -1) (by rw [z1]; ring)
    exact Or.inl ⟨on_trans k1 m1, on_trans k2 m2⟩
  · obtain ⟨m1, m2⟩ := zero_params hA hB hC hab hcd z2 z3 (k := -1) (by rw [z1]; ring)
    exact Or.inr ⟨on_trans k1 m1, on_trans k2 m2⟩

/-! ### Special cases -/

theorem vol_repeat (p q : E) : vol p q q = 0 := by rw [vol_eq]; exact cr_r p q

/-- **Both supports repeat**: possible exactly when `|p · q| ≤ 1/3`.  Unit vectors on different lines; `p ⟂ q` is allowed. -/
theorem both_repeat (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (d : Different p q) : Blocks p q p q ↔ |⟪p, q⟫_ℝ| ≤ 1 / 3 := by
  have key : ∀ q : E, ‖q‖ = 1 → Different p q → 0 < ⟪p, q⟫_ℝ → (Blocks p q p q ↔ ⟪p, q⟫_ℝ ≤ 1 / 3) := fun q nq d hA => by
    have hC : ⟪q, q⟫_ℝ = 1 := inner_self_one nq
    rw [acute hA hA (by rw [hC]; norm_num) d d, lhs, r, vol_repeat, zero_div, abs_zero, mul_zero, add_zero, eta, hC, inner_self_one np,
      Real.sq_sqrt (by positivity), mul_one, ← sq, le_div_iff₀ (by positivity)]
    constructor
    · intro h; exact abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
    · intro h; nlinarith
  rcases lt_trichotomy ⟪p, q⟫_ℝ 0 with h | h | h
  · have h' : 0 < ⟪p, -q⟫_ℝ := by rw [inner_neg_right]; linarith
    have := key (-q) (by rwa [norm_neg]) (fun c e => d (-c) (by rw [neg_smul, ← e, neg_neg])) h'
    rw [inner_neg_right] at this
    rw [abs_of_neg h, ← this]
    have t : ∀ q : E, Blocks p q p q → Blocks p (-q) p (-q) := fun q ⟨f, g, B⟩ => ⟨f, g, by
      have := B.scale 1 (-1) 1 (-1); simpa only [one_smul, neg_one_smul] using this⟩
    exact ⟨t q, fun h => by have := t _ h; rwa [neg_neg] at this⟩
  · rw [h, abs_zero]
    refine iff_of_true ?_ (by norm_num)
    have p0 := unit_ne np; have q0 := unit_ne nq
    obtain ⟨u, v, u0, v0, h1, h2, h3, h4, h5⟩ := base_of_con p0 q0 d p0 (show con p q p = 0 by rw [con, sw h, h]; ring)
    obtain ⟨w, z, w0, z0, k1, k2, k3, k4, k5⟩ := base_of_con p0 q0 d q0 (show con p q q = 0 by rw [con, h]; ring)
    exact ⟨![p, u, v], ![q, w, z], all_fin (P := fun a => a ≠ 0) p0 u0 v0, all_fin (P := fun a => a ≠ 0) q0 w0 z0, orth_fin h1 h2 h3,
      orth_fin k1 k2 k3, h, h4, h5, k4, k5⟩
  · rw [abs_of_pos h]; exact key q nq d h

/-- **Coplanar supports**, all inner products positive, unit vectors: possible exactly when `C ≥ 9 A B`. -/
theorem coplanar_supports (np : ‖p‖ = 1) (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t)
    (h : vol p q t = 0) : Blocks p q p t ↔ 9 * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ) ≤ ⟪q, t⟫_ℝ := by
  rw [acute hA hB hC d1 d2, lhs, r, h, zero_div, abs_zero, mul_zero, add_zero, eta, inner_self_one np, one_mul, Real.sq_sqrt (by positivity),
    le_div_iff₀ (by positivity)]

/-- **The test without orientation, lengths or roots**: with `P = (p·q)(p·t)(q·t)`, `N = (q·t)² (p·p)` and the determinant `D`, the contacts are
impossible exactly when `P > 0`, `N < 9P` and `27 D² P < (9P - N)²`. -/
theorem test_free (hA : ⟪p, q⟫_ℝ ≠ 0) (hB : ⟪p, t⟫_ℝ ≠ 0) (d1 : Different p q) (d2 : Different p t) :
    ¬Blocks p q p t ↔ 0 < ⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ ∧ ⟪q, t⟫_ℝ ^ 2 * ⟪p, p⟫_ℝ < 9 * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) ∧
      27 * vol p q t ^ 2 * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) < (9 * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) - ⟪q, t⟫_ℝ ^ 2 * ⟪p, p⟫_ℝ) ^ 2 := by
  have key : ∀ q t : E, 0 < ⟪p, q⟫_ℝ → 0 < ⟪p, t⟫_ℝ → Different p q → Different p t → (¬Blocks p q p t ↔ 0 < ⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ ∧
      ⟪q, t⟫_ℝ ^ 2 * ⟪p, p⟫_ℝ < 9 * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) ∧
      27 * vol p q t ^ 2 * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) < (9 * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) - ⟪q, t⟫_ℝ ^ 2 * ⟪p, p⟫_ℝ) ^ 2) :=
    fun q t hA hB d1 d2 => by
    rcases le_or_gt ⟪q, t⟫_ℝ 0 with hC | hC
    · refine iff_of_false (not_not.2 (obtuse hA hB hC d1 d2)) fun h => ?_
      have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hA hB).le hC
      linarith [h.1]
    have hN : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 (st_ne hA.ne').1
    rw [acute hA hB hC d1 d2, not_le, lhs]
    have P0 : 0 < ⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ := by positivity
    have e1 : eta p q t ^ 2 = ⟪q, t⟫_ℝ ^ 2 * ⟪p, p⟫_ℝ / (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) := by
      rw [eta, Real.sq_sqrt (by positivity)]; field_simp
    have e2 : (6 * √3 * |r p q t|) ^ 2 = 27 * vol p q t ^ 2 / (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) := by
      rw [mul_pow, mul_pow, s3, sq_abs, r, div_pow, mul_pow, Real.sq_sqrt P0.le]; field_simp; ring
    rw [e1]
    generalize ⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ = P at *
    generalize ⟪q, t⟫_ℝ ^ 2 * ⟪p, p⟫_ℝ = N at *
    have z : 0 ≤ 6 * √3 * |r p q t| := by positivity
    generalize 6 * √3 * |r p q t| = Z at *
    generalize vol p q t = D at *
    constructor
    · intro h
      have h1 : N / P < 9 := by linarith
      rw [div_lt_iff₀ P0] at h1
      refine ⟨P0, h1, ?_⟩
      have h2 : Z ^ 2 < (9 - N / P) ^ 2 := pow_lt_pow_left₀ (by linarith) z two_ne_zero
      rw [e2, show (9 : ℝ) - N / P = (9 * P - N) / P by field_simp, div_pow, div_lt_div_iff₀ P0 (by positivity)] at h2
      have h3 : P * (27 * D ^ 2 * P) < P * (9 * P - N) ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left h3 (le_of_lt P0)
    · rintro ⟨-, h1, h2⟩
      have h3 : 0 < 9 - N / P := by rw [sub_pos, div_lt_iff₀ P0]; exact h1
      have h4 : Z ^ 2 < (9 - N / P) ^ 2 := by
        rw [e2, show (9 : ℝ) - N / P = (9 * P - N) / P by field_simp, div_pow, div_lt_div_iff₀ P0 (by positivity)]
        have := mul_lt_mul_of_pos_left h2 P0
        linarith
      linarith [lt_of_pow_lt_pow_left₀ 2 h3.le h4]
  have fl : ∀ {a : E} {b : E}, ⟪a, b⟫_ℝ ≠ 0 → ∃ e : ℝ, e ^ 2 = 1 ∧ 0 < ⟪a, e • b⟫_ℝ := fun {a b} h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨-1, by norm_num, by rw [real_inner_smul_right]; linarith⟩
    · exact ⟨1, by norm_num, by rwa [one_smul]⟩
  obtain ⟨e, e2, hq⟩ := fl hA
  obtain ⟨e', e2', ht⟩ := fl hB
  have df : ∀ {c : ℝ} {b : E}, c ^ 2 = 1 → Different p b → Different p (c • b) := fun {c b} hc d k h => d (c * k) (by
    rw [mul_smul, ← h, smul_smul, ← sq, hc, one_smul])
  have bl : Blocks p (e • q) p (e' • t) ↔ Blocks p q p t := by
    constructor
    · rintro ⟨f, g, B⟩
      refine ⟨f, g, ?_⟩
      have := B.scale 1 e 1 e'
      simpa only [one_smul, smul_smul, ← sq, e2, e2'] using this
    · rintro ⟨f, g, B⟩
      refine ⟨f, g, ?_⟩
      have := B.scale 1 e 1 e'
      simpa only [one_smul] using this
  have h := key _ _ hq ht (df e2 d1) (df e2' d2)
  rw [bl] at h
  have v : vol p (e • q) (e' • t) = e * e' * vol p q t := by
    simp only [vol, Matrix.det_fin_three]; simp; ring
  rw [h, v]
  simp only [real_inner_smul_right, real_inner_smul_left]
  have e4 : (e * e') ^ 2 = 1 := by rw [mul_pow, e2, e2', one_mul]
  have g1 : e * ⟪p, q⟫_ℝ * (e' * ⟪p, t⟫_ℝ) * (e' * (e * ⟪q, t⟫_ℝ)) = ⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ := by
    linear_combination (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) * e4
  have g2 : (e' * (e * ⟪q, t⟫_ℝ)) ^ 2 * ⟪p, p⟫_ℝ = ⟪q, t⟫_ℝ ^ 2 * ⟪p, p⟫_ℝ := by linear_combination (⟪q, t⟫_ℝ ^ 2 * ⟪p, p⟫_ℝ) * e4
  have g3 : (e * e' * vol p q t) ^ 2 = vol p q t ^ 2 := by rw [mul_pow, e4, one_mul]
  rw [g1, g2, g3]

end RepeatedSupports
