import TwoTerminals.Hand

/-!
# The two remaining cases for four bases (027f, "Two successive projections", "Opposite chains give the optimum")
-/

open scoped InnerProductSpace
open TriangleRules

namespace TwoTerminals

/-- Two successive projections `Y → Z → W`: `Y·W ≥ 2|W|² - |Y||W|`; in the text `l ≤ (1 + e·n)/2`. -/
theorem two_proj {Y Z W : E} (h1 : ⟪Y, Z⟫_ℝ = ⟪Z, Z⟫_ℝ) (h2 : ⟪Z, W⟫_ℝ = ⟪W, W⟫_ℝ) : 2 * ‖W‖ ^ 2 - ‖Y‖ * ‖W‖ ≤ ⟪Y, W⟫_ℝ := by
  have k := (abs_le.1 (abs_real_inner_le_norm ((2 : ℝ) • Z - Y) W)).2
  rw [circle h1, inner_sub_left, real_inner_smul_left, h2, real_inner_self_eq_norm_sq] at k
  linarith

theorem poly_pos (B : ℝ) : 13 / 4 * (1 + B ^ 2) < 9 * (1 + 2 * B ^ 2 - 3 / 2 * B) ^ 2 := by
  have h1 := sq_nonneg (6 * B ^ 2 - 9 / 2 * B + 1)
  have h2 := sq_nonneg (B - 36 / 83)
  have : 9 * (1 + 2 * B ^ 2 - 3 / 2 * B) ^ 2 - 13 / 4 * (1 + B ^ 2) =
      (6 * B ^ 2 - 9 / 2 * B + 1) ^ 2 + 83 / 4 * (B - 36 / 83) ^ 2 + (19 / 4 - 83 / 4 * (36 / 83) ^ 2) := by ring
  norm_num at this ⊢
  linarith

/-- The square of the sum of the parts of `U`, `U'` at right angles to `Y`, `Y'`. -/
theorem parts {Y Y' U U' : E} {s a a' p : ℝ} (s0 : s ≠ 0) (h1 : ⟪Y, Y⟫_ℝ = s) (h2 : ⟪Y', Y'⟫_ℝ = s) (h3 : ⟪Y, U⟫_ℝ = a)
    (h4 : ⟪Y', U'⟫_ℝ = a') (h5 : ⟪Y, U'⟫_ℝ = -(p * a')) (h6 : ⟪Y', U⟫_ℝ = -(p * a)) (h7 : ⟪Y, Y'⟫_ℝ = -(p * s)) :
    0 ≤ ‖U‖ ^ 2 - a ^ 2 / s + (‖U'‖ ^ 2 - a' ^ 2 / s) + 2 * (⟪U, U'⟫_ℝ + p * a * a' / s) := by
  have G := @inner_self_nonneg ℝ E _ _ _ ((U - (a / s) • Y) + (U' - (a' / s) • Y'))
  rw [RCLike.re_to_real] at G
  have c1 : ⟪U, Y⟫_ℝ = a := by rw [real_inner_comm]; exact h3
  have c2 : ⟪U', Y'⟫_ℝ = a' := by rw [real_inner_comm]; exact h4
  have c3 : ⟪U', Y⟫_ℝ = -(p * a') := by rw [real_inner_comm]; exact h5
  have c4 : ⟪U, Y'⟫_ℝ = -(p * a) := by rw [real_inner_comm]; exact h6
  have c5 : ⟪Y', Y⟫_ℝ = -(p * s) := by rw [real_inner_comm]; exact h7
  have c6 : ⟪U', U⟫_ℝ = ⟪U, U'⟫_ℝ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h1, h2, h3, h4, h5, h6, h7, c1, c2, c3, c4, c5, c6] at G
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  refine G.trans_eq ?_
  field_simp; ring

/-- **Four bases** (`01-02-13-134`): impossible if `(x·y)² > 4/13`, that is `|x·y| > 0.55470`. -/
theorem caseD {x y a₁ b₁ z a₂ b₂ w a₃ b₃ r a b c : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (B₁ : Base a₁ b₁ z) (B₂ : Base a₂ b₂ w)
    (B₃ : Base a₃ b₃ r) (B : Base a b c) (h1 : ⟪x, a₁⟫_ℝ = 0) (h2 : ⟪y, b₁⟫_ℝ = 0) (h3 : ⟪x, a₂⟫_ℝ = 0) (h4 : ⟪z, b₂⟫_ℝ = 0)
    (h5 : ⟪y, a₃⟫_ℝ = 0) (h6 : ⟪w, b₃⟫_ℝ = 0) (h7 : ⟪y, a⟫_ℝ = 0) (h8 : ⟪w, b⟫_ℝ = 0) (h9 : ⟪r, c⟫_ℝ = 0)
    (hp : 4 / 13 < ⟪x, y⟫_ℝ ^ 2) : False := by
  have h0 : ⟪x, y⟫_ℝ ≠ 0 := fun h => by rw [h] at hp; norm_num at hp
  have e1 := through B₁ h1 h2
  have e2 := through B₂ h3 h4
  have z0 : ⟪x, z⟫_ℝ ≠ 0 := fun h => h0 (by rw [e1, h, zero_mul])
  have w0 : ⟪x, w⟫_ℝ ≠ 0 := fun h => z0 (by rw [e2, h, zero_mul])
  have k := caseTwo hy B₂.c1 B₃ B h5 h6 h7 h8 h9
  have j := two_proj (pl_proj hx B₁.c1 h0 e1) (pl_proj hx B₂.c1 z0 e2)
  have yw := pl_inner hx h0 w0
  have sy := pl_sq hx hy h0
  have sw := pl_sq hx B₂.c1 w0
  rw [real_inner_self_eq_norm_sq] at sy sw
  have k2 : ⟪y, w⟫_ℝ ^ 2 ≤ 1 / 9 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪y, w⟫_ℝ]
  rw [yw] at k2
  set N := ⟪pl x y, pl x w⟫_ℝ
  set A := ‖pl x y‖ with hA
  set B := ‖pl x w‖ with hB
  set p := ⟪x, y⟫_ℝ
  set τ := ⟪x, w⟫_ℝ
  have A0 : 0 ≤ A := norm_nonneg _
  have B0 : 0 ≤ B := norm_nonneg _
  have A1 : A ^ 2 < 9 / 4 := by nlinarith [sq_nonneg A]
  have A2 : A ≤ 3 / 2 := by nlinarith
  have N1 : 1 + 2 * B ^ 2 - 3 / 2 * B ≤ 1 + N := by nlinarith
  have N0 : 0 < 1 + 2 * B ^ 2 - 3 / 2 * B := by nlinarith [sq_nonneg (B - 3 / 8)]
  have N2 : (1 + 2 * B ^ 2 - 3 / 2 * B) ^ 2 ≤ (1 + N) ^ 2 := pow_le_pow_left₀ N0.le N1 2
  have g := poly_pos B
  have u : 9 * (1 + N) ^ 2 ≤ (1 + A ^ 2) * (1 + B ^ 2) := by
    calc 9 * (1 + N) ^ 2 = 9 * ((p ^ 2 * (1 + A ^ 2)) * (τ ^ 2 * (1 + B ^ 2)) * (1 + N) ^ 2) := by rw [sy, sw]; ring
      _ = 9 * ((p * τ * (1 + N)) ^ 2) * ((1 + A ^ 2) * (1 + B ^ 2)) := by ring
      _ ≤ 1 * ((1 + A ^ 2) * (1 + B ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _
  have v : (1 + A ^ 2) * (1 + B ^ 2) ≤ 13 / 4 * (1 + B ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- The end of the second case, for numbers: `s = R²`, `a = U·Y`, `B = |U|`. -/
theorem scalar_end {p s R a B : ℝ} (p0 : 0 < p) (p1 : p < 1) (hs : p ^ 2 * (1 + s) = 1) (R0 : 0 < R) (hR : R ^ 2 = s) (B0 : 0 ≤ B)
    (c1 : 2 * B ^ 2 - R * B ≤ a) (c2 : |a| ≤ R * B) (h : p + 2 * p * a + (1 - p) * a ^ 2 / s - B ^ 2 ≤ 0) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ HH p t ≤ 0 := by
  have s0 : 0 < s := hR ▸ by positivity
  rcases B0.eq_or_lt with h0 | hB
  · rw [← h0, mul_zero] at c2
    have : a = 0 := abs_nonpos_iff.1 c2
    rw [this, ← h0] at h
    norm_num at h; linarith
  set u := a / (R * B) with hu
  have RB : 0 < R * B := by positivity
  have ha : a = R * B * u := by rw [hu]; field_simp
  have u2 := abs_le.1 c2
  have u3 : u ≤ 1 := (div_le_one RB).2 u2.2
  have u4 : -1 ≤ u := by rw [hu, le_div_iff₀ RB]; linarith [u2.1]
  set l := B / R with hl
  have hBl : B = R * l := by rw [hl]; field_simp
  have l0 : 0 < l := by positivity
  have lt : l ≤ (1 + u) / 2 := by
    rw [ha, hBl] at c1
    have : (R * R * l) * (2 * l) ≤ (R * R * l) * (1 + u) := by linarith
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  refine ⟨(1 + u) / 2, by linarith, by linarith, ?_⟩
  set t := (1 + u) / 2 with ht
  have t0 : 0 < t := by linarith
  have hut : u = 2 * t - 1 := by rw [ht]; ring
  have h' : p + 2 * p * s * l * u + (1 - p) * s * l ^ 2 * u ^ 2 - s * l ^ 2 ≤ 0 := by
    have e : p + 2 * p * a + (1 - p) * a ^ 2 / s - B ^ 2 = p + 2 * p * s * l * u + (1 - p) * s * l ^ 2 * u ^ 2 - s * l ^ 2 := by
      rw [ha, hBl, ← hR]; field_simp
    rwa [← e]
  -- concave in `l`, positive at `0`
  have cc : p + 2 * p * s * t * u + (1 - p) * s * t ^ 2 * u ^ 2 - s * t ^ 2 ≤ 0 := by
    have k1 : 0 ≤ 1 - (1 - p) * u ^ 2 := by nlinarith [sq_nonneg u]
    have k2 : 0 ≤ s * (1 - (1 - p) * u ^ 2) * (l * t) * (t - l) := mul_nonneg (by positivity) (by linarith)
    have k3 : 0 ≤ (t - l) * p := mul_nonneg (by linarith) p0.le
    have : l * (p + 2 * p * s * t * u + (1 - p) * s * t ^ 2 * u ^ 2 - s * t ^ 2) ≤ l * 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos t0.le h'
      nlinarith
    exact le_of_mul_le_mul_left this l0
  have q : 1 - p ^ 2 ≠ 0 := by nlinarith
  have hs' : s = (1 - p ^ 2) / p ^ 2 := by field_simp; linarith
  have key : s * HH p t = p + 2 * p * s * t * u + (1 - p) * s * t ^ 2 * u ^ 2 - s * t ^ 2 := by
    unfold HH
    rw [hut, hs']; field_simp; ring
  rw [← key] at cc
  exact nonpos_of_mul_nonpos_right cc s0

/-- **Four bases** (`01-01-02-134`): `H_p(t) ≤ 0` for some `t` in `[0, 1]`, where `p = x·y > 0`. -/
theorem caseE {x y a₁ b₁ z a₂ b₂ w a₃ b₃ r a b c : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (B₁ : Base a₁ b₁ z) (B₂ : Base a₂ b₂ w)
    (B₃ : Base a₃ b₃ r) (B : Base a b c) (h1 : ⟪x, a₁⟫_ℝ = 0) (h2 : ⟪y, b₁⟫_ℝ = 0) (h3 : ⟪x, a₂⟫_ℝ = 0) (h4 : ⟪y, b₂⟫_ℝ = 0)
    (h5 : ⟪x, a₃⟫_ℝ = 0) (h6 : ⟪z, b₃⟫_ℝ = 0) (h7 : ⟪y, a⟫_ℝ = 0) (h8 : ⟪w, b⟫_ℝ = 0) (h9 : ⟪r, c⟫_ℝ = 0)
    (hp : 0 < ⟪x, y⟫_ℝ) : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ HH ⟪x, y⟫_ℝ t ≤ 0 := by
  have h0 := hp.ne'
  have h0' : ⟪y, x⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
  have p1 : ⟪x, y⟫_ℝ ≤ 1 := by have := real_inner_le_norm x y; rwa [hx, hy, mul_one] at this
  rcases p1.eq_or_lt with p1 | p1
  · exact ⟨0, le_rfl, zero_le_one, by rw [p1]; norm_num [HH]⟩
  have e1 := through B₁ h1 h2
  have e2 := through B₂ h3 h4
  have e3 := through B₃ h5 h6
  have e4 := through B h7 h8
  have z0 : ⟪x, z⟫_ℝ ≠ 0 := fun h => h0 (by rw [e1, h, zero_mul])
  have w0 : ⟪y, w⟫_ℝ ≠ 0 := fun h => h0 (by rw [e2, h, mul_zero])
  have r0 : ⟪x, r⟫_ℝ ≠ 0 := fun h => z0 (by rw [e3, h, zero_mul])
  have c0 : ⟪y, c⟫_ℝ ≠ 0 := fun h => w0 (by rw [e4, h, zero_mul])
  have j := two_proj (pl_proj hx B₁.c1 h0 e1) (pl_proj hx B₃.c1 z0 e3)
  have j' := two_proj (pl_proj hy B₂.c1 h0' (by rw [real_inner_comm, e2]; ring)) (pl_proj hy B.c1 w0 e4)
  have sy := pl_sq hx hy h0
  have sx := pl_sq hy hx h0'
  have uy := pl_pole hx r0
  have uy' := pl_pole hy c0
  have c2 := abs_real_inner_le_norm (pl x y) (pl x r)
  have c2' := abs_real_inner_le_norm (pl y x) (pl y c)
  -- the displayed vectors are at a right angle
  have o : ⟪x + pl x r, y + pl y c⟫_ℝ = 0 := by
    have : ⟪r, c⟫_ℝ = ⟪x, r⟫_ℝ * ⟪y, c⟫_ℝ * ⟪x + pl x r, y + pl y c⟫_ℝ := by
      conv_lhs => rw [pl_spec r0, pl_spec c0]
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [h9] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero r0 c0)
  rw [real_inner_self_eq_norm_sq] at sx sy
  set p := ⟪x, y⟫_ℝ with hp'
  have hyx : ⟪y, x⟫_ℝ = p := real_inner_comm _ _
  rw [hyx] at sx
  set U := pl x r
  set U' := pl y c
  have Yd : pl x y = p⁻¹ • y - x := rfl
  have Yd' : pl y x = p⁻¹ • x - y := by unfold pl; rw [hyx]
  set Y := pl x y
  set Y' := pl y x
  set s := ‖Y‖ ^ 2 with hs
  have ss : ‖Y'‖ ^ 2 = s := by
    have : p ^ 2 * (1 + ‖Y'‖ ^ 2) = p ^ 2 * (1 + s) := by rw [sx, sy]
    linarith [mul_left_cancel₀ (pow_ne_zero 2 h0) this]
  have s0 : 0 < s := by
    have : 0 ≤ s := sq_nonneg _
    by_contra h
    have : s = 0 := by linarith
    rw [this] at sy; nlinarith
  have R0 : 0 < ‖Y‖ := lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [hs, ← h] at s0; norm_num at s0)
  have nn' : ‖Y'‖ = ‖Y‖ := by rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ss]
  set a := ⟪Y, U⟫_ℝ with haa
  set a' := ⟪Y', U'⟫_ℝ with haa'
  -- mixed products
  have m1 : ⟪y, U⟫_ℝ = p * a := by
    rw [haa, Yd, inner_sub_left, real_inner_smul_left, uy]; field_simp; ring
  have m2 : ⟪x, U'⟫_ℝ = p * a' := by
    rw [haa', Yd', inner_sub_left, real_inner_smul_left, uy']; field_simp; ring
  have m3 : ⟪Y, U'⟫_ℝ = -(p * a') := by rw [Yd, inner_sub_left, real_inner_smul_left, uy', m2]; ring
  have m4 : ⟪Y', U⟫_ℝ = -(p * a) := by rw [Yd', inner_sub_left, real_inner_smul_left, uy, m1]; ring
  have m5 : ⟪Y, Y'⟫_ℝ = -(p * s) := by
    have i := mul_inv_cancel₀ h0
    have e : ⟪Y, Y'⟫_ℝ = p⁻¹ * (p⁻¹ * p) - p⁻¹ - (p⁻¹ - p) := by
      rw [Yd, Yd', inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, hyx, one_of hy, one_of hx]
      ring
    rw [e]
    have : p * (p * s) = 1 - p ^ 2 := by linarith
    have : p * s = p⁻¹ - p := by
      calc p * s = p * p⁻¹ * (p * s) := by rw [i, one_mul]
        _ = p⁻¹ * (p * (p * s)) := by ring
        _ = p⁻¹ - p * (p * p⁻¹) := by rw [this]; ring
        _ = _ := by rw [i, mul_one]
    rw [this]
    linear_combination p⁻¹ * i
  have o' : p + p * a' + p * a + ⟪U, U'⟫_ℝ = 0 := by
    rw [inner_add_left, inner_add_right, inner_add_right, ← hp', m2, real_inner_comm y U, m1] at o; linarith
  -- the parts at right angles to the plane of `x`, `y`
  have G := parts s0.ne' (real_inner_self_eq_norm_sq Y) (by rw [real_inner_self_eq_norm_sq, ss]) haa.symm haa'.symm m3 m4 m5
  have am : 2 * (p * a * a' / s) ≤ p * a ^ 2 / s + p * a' ^ 2 / s := by
    rw [← add_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ s0.le
    have := mul_nonneg hp.le (sq_nonneg (a - a'))
    linarith
  have sum : (p + 2 * p * a + (1 - p) * a ^ 2 / s - ‖U‖ ^ 2) + (p + 2 * p * a' + (1 - p) * a' ^ 2 / s - ‖U'‖ ^ 2) ≤ 0 := by
    have f1 : (1 - p) * a ^ 2 / s = a ^ 2 / s - p * a ^ 2 / s := by ring
    have f2 : (1 - p) * a' ^ 2 / s = a' ^ 2 / s - p * a' ^ 2 / s := by ring
    rw [f1, f2]; linarith
  rcases le_or_gt (p + 2 * p * a + (1 - p) * a ^ 2 / s - ‖U‖ ^ 2) 0 with h | h
  · exact scalar_end hp p1 sy R0 rfl (norm_nonneg U) (by linarith) c2 h
  · rw [nn'] at j' c2'
    exact scalar_end (a := a') hp p1 sy R0 rfl (norm_nonneg U') (by linarith) c2' (by linarith)

end TwoTerminals
