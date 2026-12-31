import FiveOnAPlane.Statement

/-! # The quintic of math-model 053c, section 3

The two equations `p = q = 0` of the text have one solution with `X, Y > 0`.  The text takes the determinant of Sylvester; here
the unknown `Y` is eliminated by four divisions (num/cert.py wrote the cofactors, `ring` checks them). -/

namespace FiveOnAPlane

/-- The polynomial `P` of the text. -/
noncomputable def quintic (X : ℝ) : ℝ := 26 * X ^ 5 + 556 * X ^ 4 + 1110 * X ^ 3 - 1267 * X ^ 2 - 598 * X - 95

/-- The left side of the first equation, `7 ⟂ 15`. -/
noncomputable def eqP (X Y : ℝ) : ℝ :=
  let A := (1 + X) ^ 3; let B := X * Y + 2 * X + 2; let C := A ^ 2 + X * Y * B ^ 2
  let u := -Y * (1 + X); let s := 1 - X ^ 2 - X * Y; let t := 2 * X + Y + 2
  X * B ^ 2 * u + C * s + X * A * B * t

/-- The left side of the second equation, `9 ⟂ 16`. -/
noncomputable def eqQ (X Y : ℝ) : ℝ :=
  let A := (1 + X) ^ 3; let B := X * Y + 2 * X + 2
  let u := -Y * (1 + X); let s := 1 - X ^ 2 - X * Y; let t := 2 * X + Y + 2
  A * B * (s - 2 * u) + (X * Y * B ^ 2 - A ^ 2) * t

theorem quintic_root : ∃ X : ℝ, (108720 / 100000 < X ∧ X < 108721 / 100000) ∧ quintic X = 0 := by
  have hc : ContinuousOn quintic (Set.Icc (108720 / 100000) (108721 / 100000)) := by
    unfold quintic; fun_prop
  obtain ⟨X, hX, h⟩ := intermediate_value_Ioo (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Ioo (quintic (108720 / 100000)) (quintic (108721 / 100000)) by constructor <;> norm_num [quintic])
  exact ⟨X, hX, h⟩

/-- **The positive root of the quintic**, 1.0872... -/
noncomputable def X7 : ℝ := quintic_root.choose

theorem X7_gt : 108720 / 100000 < X7 := quintic_root.choose_spec.1.1
theorem X7_lt : X7 < 108721 / 100000 := quintic_root.choose_spec.1.2
theorem X7_root : quintic X7 = 0 := quintic_root.choose_spec.2
theorem X7_pos : 0 < X7 := by have := X7_gt; linarith

/-- **There is one positive root.** -/
theorem quintic_unique {X a : ℝ} (hX : 0 < X) (ha : 0 < a) (h : quintic X = 0) (h' : quintic a = 0) : X = a := by
  have e : (X - a) * (26 * X ^ 2 * a ^ 2 * (X ^ 2 + X * a + a ^ 2) + 556 * X ^ 2 * a ^ 2 * (X + a) + 1110 * X ^ 2 * a ^ 2 +
      598 * X * a + 95 * (X + a)) = 0 := by
    unfold quintic at h h'; linear_combination a ^ 2 * h - X ^ 2 * h'
  linarith [(mul_eq_zero.1 e).resolve_right (by positivity)]

/-- The second unknown of the text as a polynomial in the root. -/
noncomputable def Y7 : ℝ :=
  (-188851338 * X7 ^ 4 - 3941093958 * X7 ^ 3 - 5811744990 * X7 ^ 2 + 13908356156 * X7 + 797044574) / 2782473335

/-- Bounds for powers of the root. -/
theorem X7_pow (k : ℕ) : (108720 / 100000 : ℝ) ^ k ≤ X7 ^ k ∧ X7 ^ k ≤ (108721 / 100000 : ℝ) ^ k :=
  ⟨pow_le_pow_left₀ (by norm_num) X7_gt.le k, pow_le_pow_left₀ X7_pos.le X7_lt.le k⟩

theorem Y7_bounds : 1335 / 1000 < Y7 ∧ Y7 < 134 / 100 := by
  obtain ⟨a2, b2⟩ := X7_pow 2
  obtain ⟨a3, b3⟩ := X7_pow 3
  obtain ⟨a4, b4⟩ := X7_pow 4
  have a1 := X7_gt
  have b1 := X7_lt
  norm_num at a2 b2 a3 b3 a4 b4
  unfold Y7
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- **The solution of the two equations** (section 3). -/
theorem two_equations {X Y : ℝ} (hX : 0 < X) (hp : eqP X Y = 0) (hq : eqQ X Y = 0) : X = X7 ∧ Y = Y7 := by
  simp only [eqP] at hp
  simp only [eqQ] at hq
  have r3 : ((1) + (9) * X + (19) * X ^ 2 + (3) * X ^ 3 + (-33) * X ^ 4 + (-41) * X ^ 5 + (-19) * X ^ 6 + (-3) * X ^ 7) + ((4) * X + (17) * X ^ 2 + (20) * X ^ 3 + (2) * X ^ 4 + (-8) * X ^ 5 + (-3) * X ^ 6) * Y + ((3) * X ^ 2 + (11) * X ^ 3 + (9) * X ^ 4 + (1) * X ^ 5) * Y ^ 2 + ((1) * X ^ 4) * Y ^ 3 = 0 := by
    have : (1 + X) * (((1) + (9) * X + (19) * X ^ 2 + (3) * X ^ 3 + (-33) * X ^ 4 + (-41) * X ^ 5 + (-19) * X ^ 6 + (-3) * X ^ 7) + ((4) * X + (17) * X ^ 2 + (20) * X ^ 3 + (2) * X ^ 4 + (-8) * X ^ 5 + (-3) * X ^ 6) * Y + ((3) * X ^ 2 + (11) * X ^ 3 + (9) * X ^ 4 + (1) * X ^ 5) * Y ^ 2 + ((1) * X ^ 4) * Y ^ 3) = 0 := by linear_combination (((1))) * hp + (((1) * X)) * hq
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have r2 : ((3) + (25) * X + (39) * X ^ 2 + (-27) * X ^ 3 + (-97) * X ^ 4 + (-63) * X ^ 5 + (-9) * X ^ 6 + (1) * X ^ 7) + ((12) * X + (42) * X ^ 2 + (23) * X ^ 3 + (-12) * X ^ 4 + (-1) * X ^ 5 + (4) * X ^ 6) * Y + ((9) * X ^ 2 + (23) * X ^ 3 + (6) * X ^ 4 + (3) * X ^ 5) * Y ^ 2 = 0 := by
    have : (1 + X) ^ 3 * (((3) + (25) * X + (39) * X ^ 2 + (-27) * X ^ 3 + (-97) * X ^ 4 + (-63) * X ^ 5 + (-9) * X ^ 6 + (1) * X ^ 7) + ((12) * X + (42) * X ^ 2 + (23) * X ^ 3 + (-12) * X ^ 4 + (-1) * X ^ 5 + (4) * X ^ 6) * Y + ((9) * X ^ 2 + (23) * X ^ 3 + (6) * X ^ 4 + (3) * X ^ 5) * Y ^ 2) = 0 := by linear_combination (((1) * X ^ 3)) * hq + (((3) + (7) * X + (3) * X ^ 2 + (-1) * X ^ 3) + ((-1) * X ^ 2) * Y) * r3
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have r1 : ((19) + (225) * X + (1022) * X ^ 2 + (2130) * X ^ 3 + (1585) * X ^ 4 + (-233) * X ^ 5 + (-1148) * X ^ 6 + (-888) * X ^ 7 + (-270) * X ^ 8 + (-26) * X ^ 9) + ((19) * X + (109) * X ^ 2 + (225) * X ^ 3 + (119) * X ^ 4 + (-490) * X ^ 5 + (-524) * X ^ 6 + (-244) * X ^ 7 + (-26) * X ^ 8) * Y = 0 := by
    have : (X ^ 2 * (1 + X) ^ 2) * (((19) + (225) * X + (1022) * X ^ 2 + (2130) * X ^ 3 + (1585) * X ^ 4 + (-233) * X ^ 5 + (-1148) * X ^ 6 + (-888) * X ^ 7 + (-270) * X ^ 8 + (-26) * X ^ 9) + ((19) * X + (109) * X ^ 2 + (225) * X ^ 3 + (119) * X ^ 4 + (-490) * X ^ 5 + (-524) * X ^ 6 + (-244) * X ^ 7 + (-26) * X ^ 8) * Y) = 0 := by linear_combination (((81) + (414) * X + (637) * X ^ 2 + (330) * X ^ 3 + (174) * X ^ 4 + (36) * X ^ 5 + (9) * X ^ 6)) * r3 + (((-27) + (-156) * X + (-310) * X ^ 2 + (-268) * X ^ 3 + (-122) * X ^ 4 + (-34) * X ^ 5 + (1) * X ^ 6) + ((-9) * X ^ 2 + (-23) * X ^ 3 + (-6) * X ^ 4 + (-3) * X ^ 5) * Y) * r2
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have r0 : quintic X = 0 := by
    have : (X * (1 + X) ^ 6 * (1 + 4 * X) * (9 + 23 * X + 6 * X ^ 2 + 3 * X ^ 3) ^ 2) * quintic X = 0 := by
      unfold quintic; linear_combination (-1/2) * ((((361) + (4142) * X + (20431) * X ^ 2 + (53572) * X ^ 3 + (57947) * X ^ 4 + (-73182) * X ^ 5 + (-329843) * X ^ 6 + (-406600) * X ^ 7 + (-80) * X ^ 8 + (443748) * X ^ 9 + (507508) * X ^ 10 + (281192) * X ^ 11 + (86784) * X ^ 12 + (12688) * X ^ 13 + (676) * X ^ 14)) * r2 + (((-57) + (356) * X + (6772) * X ^ 2 + (30926) * X ^ 3 + (67096) * X ^ 4 + (77068) * X ^ 5 + (37632) * X ^ 6 + (-15088) * X ^ 7 + (-30991) * X ^ 8 + (-16110) * X ^ 9 + (-3342) * X ^ 10 + (-16) * X ^ 11 + (26) * X ^ 12) + ((-171) * X + (-1418) * X ^ 2 + (-4646) * X ^ 3 + (-6957) * X ^ 4 + (-4) * X ^ 5 + (14597) * X ^ 6 + (16831) * X ^ 7 + (10460) * X ^ 8 + (3634) * X ^ 9 + (888) * X ^ 10 + (78) * X ^ 11) * Y) * r1)
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hX7 : X = X7 := quintic_unique hX X7_pos r0 X7_root
  refine ⟨hX7, ?_⟩
  -- the last remainder is linear in Y, and the quintic turns it into the formula of the text
  have g := X7_gt
  have g' := X7_lt
  rw [← hX7] at g g'
  have p := fun k => X7_pow k
  rw [← hX7] at p
  have k : ((19) * X + (109) * X ^ 2 + (225) * X ^ 3 + (119) * X ^ 4 + (-490) * X ^ 5 + (-524) * X ^ 6 + (-244) * X ^ 7 + (-26) * X ^ 8) ≠ 0 := by
    apply ne_of_lt
    obtain ⟨-, b1⟩ := p 1
    obtain ⟨-, b2⟩ := p 2
    obtain ⟨-, b3⟩ := p 3
    obtain ⟨-, b4⟩ := p 4
    obtain ⟨a5, -⟩ := p 5
    obtain ⟨a6, -⟩ := p 6
    obtain ⟨a7, -⟩ := p 7
    obtain ⟨a8, -⟩ := p 8
    norm_num at b1 b2 b3 b4 a5 a6 a7 a8
    linarith
  apply mul_left_cancel₀ k
  unfold Y7
  rw [← hX7]
  unfold quintic at r0
  linear_combination r1 - ((-1 / 5) + (-3246489857 / 2782473335) * X + (-1154409887 / 556494667) * X ^ 2 + (-5940123877 / 2782473335) * X ^ 3 + (55322632 / 556494667) * X ^ 4 + (2724357612 / 2782473335) * X ^ 5 + (1674877902 / 2782473335) * X ^ 6 + (188851338 / 2782473335) * X ^ 7) * r0

end FiveOnAPlane
