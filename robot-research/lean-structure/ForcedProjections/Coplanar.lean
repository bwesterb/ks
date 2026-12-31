import ForcedProjections.Statement
import FourAngles.Examples

/-! # When four coplanar rays block two bases (057zzy, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles

namespace ForcedProjections

variable {p q s t h : E} {F G F' G' : Fin 3 → E} {T : ℝ}

theorem dual_eq (s t x : E) : dual s t x = 4 * ⟪s, t⟫_ℝ * ⟪s, x⟫_ℝ * ⟪t, x⟫_ℝ - ⟪cr s t, x⟫_ℝ ^ 2 := by rw [gram_cr]; rfl

theorem Four.ne (H : Four p q s t) : p ≠ 0 ∧ q ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 := by
  obtain ⟨a, b, -⟩ := H.pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at a b

theorem flat {a b c : E} (h0 : h ≠ 0) (a0 : a ≠ 0) (hab : Different a b) (ha : ⟪h, a⟫_ℝ = 0) (hb : ⟪h, b⟫_ℝ = 0) (hc : ⟪h, c⟫_ℝ = 0) :
    ⟪cr a b, c⟫_ℝ = 0 := by
  obtain ⟨r, e⟩ := along a0 hab h0 (cr_l a b) (cr_r a b) ha hb
  rw [e, real_inner_smul_left, hc, mul_zero]

/-- The other two orders of the pairs. -/
theorem Four.swap (H : Four p q s t) : Four s t p q := by
  obtain ⟨⟨h, h0, h1, h2, h3, h4⟩, ⟨a1, a2, a3, a4, a5, a6⟩, d1, d2, d3, d4, d5, d6⟩ := H
  have p0 : p ≠ 0 := by rintro rfl; simp at a1
  have q0 : q ≠ 0 := by rintro rfl; simp at a1
  exact ⟨⟨h, h0, h3, h4, h1, h2⟩, ⟨a2, a1, by rwa [real_inner_comm], by rwa [real_inner_comm], by rwa [real_inner_comm], by rwa [real_inner_comm]⟩,
    d2, d1, d3.symm' p0, d5.symm' q0, d4.symm' p0, d6.symm' q0⟩

/-- The contacts of coplanar rays are clean: `x` is never `p` or `q`, and `y` never `s` or `t`. -/
theorem Four.clean (H : Four p q s t) : Clean p q s t := by
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨⟨h, h0, h1, h2, h3, h4⟩, ⟨a1, a2, a3, a4, a5, a6⟩, d1, d2, -⟩ := H
  have a3' := a3; have a4' := a4; have a5' := a5; have a6' := a6
  rw [real_inner_comm] at a3' a4' a5' a6'
  refine Examples.clean_of_dual a1.ne' a2.ne' d1 d2 ?_ ?_ ?_ ?_ <;> rw [dual_eq]
  · rw [flat h0 s0 d2 h3 h4 h1, zero_pow two_ne_zero, sub_zero]; positivity
  · rw [flat h0 s0 d2 h3 h4 h2, zero_pow two_ne_zero, sub_zero]; positivity
  · rw [flat h0 p0 d1 h1 h2 h3, zero_pow two_ne_zero, sub_zero]; positivity
  · rw [flat h0 p0 d1 h1 h2 h4, zero_pow two_ne_zero, sub_zero]; positivity

/-- `X, Y, Z` are positive, and their squares. -/
theorem root_pos {a b c d : E} (h1 : 0 < ⟪a, b⟫_ℝ) (h2 : 0 < ⟪c, d⟫_ℝ) : 0 < root a b c d ∧ root a b c d ^ 2 = ⟪a, b⟫_ℝ * ⟪c, d⟫_ℝ :=
  ⟨Real.sqrt_pos.2 (mul_pos h1 h2), Real.sq_sqrt (mul_pos h1 h2).le⟩

/-- **The formula behind sections 1 and 2.**  `x = ρ p + q + T (p × q)` with `ρ = (p·q) T²` runs through the first conic.  The second base can be
added exactly if `dual ≤ 0`, and `(p·q) dual = 4 X² (√(ps·pt) ρ - √(qs·qt))² + ρ (Y+Z)² (4 X² - (Y-Z)²)`. -/
theorem Four.key (H : Four p q s t) (T : ℝ) : ⟪p, q⟫_ℝ * dual s t (par p q 1 T) =
    4 * root p q s t ^ 2 * (√(⟪p, s⟫_ℝ * ⟪p, t⟫_ℝ) * (⟪p, q⟫_ℝ * T ^ 2) - √(⟪q, s⟫_ℝ * ⟪q, t⟫_ℝ)) ^ 2
      + (⟪p, q⟫_ℝ * T ^ 2) * (root p s q t + root p t q s) ^ 2 * (4 * root p q s t ^ 2 - (root p s q t - root p t q s) ^ 2) := by
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨⟨h, h0, h1, h2, h3, h4⟩, ⟨a1, a2, a3, a4, a5, a6⟩, d1, d2, -⟩ := H
  have x2 := (root_pos a1 a2).2
  have y2 := (root_pos a3 a6).2
  have z2 := (root_pos a4 a5).2
  have α2 := Real.sq_sqrt (mul_pos a3 a4).le
  have β2 := Real.sq_sqrt (mul_pos a5 a6).le
  have αβ : √(⟪p, s⟫_ℝ * ⟪p, t⟫_ℝ) * √(⟪q, s⟫_ℝ * ⟪q, t⟫_ℝ) = root p s q t * root p t q s := by
    rw [root, root, ← Real.sqrt_mul (mul_pos a3 a4).le, ← Real.sqrt_mul (mul_pos a3 a6).le]; congr 1; ring
  have e1 : ⟪s, par p q 1 T⟫_ℝ = ⟪p, q⟫_ℝ * T ^ 2 * ⟪p, s⟫_ℝ + ⟪q, s⟫_ℝ := by
    simp only [par, inner_add_right, real_inner_smul_right, sw (flat h0 p0 d1 h1 h2 h3), real_inner_comm p s, real_inner_comm q s]; ring
  have e2 : ⟪t, par p q 1 T⟫_ℝ = ⟪p, q⟫_ℝ * T ^ 2 * ⟪p, t⟫_ℝ + ⟪q, t⟫_ℝ := by
    simp only [par, inner_add_right, real_inner_smul_right, sw (flat h0 p0 d1 h1 h2 h4), real_inner_comm p t, real_inner_comm q t]; ring
  have e3 : ⟪cr s t, par p q 1 T⟫_ℝ = T * (⟪p, s⟫_ℝ * ⟪q, t⟫_ℝ - ⟪p, t⟫_ℝ * ⟪q, s⟫_ℝ) := by
    simp only [par, inner_add_right, real_inner_smul_right, flat h0 s0 d2 h3 h4 h1, flat h0 s0 d2 h3 h4 h2, inner_cr_cr,
      real_inner_comm p s, real_inner_comm q s, real_inner_comm p t, real_inner_comm q t]; ring
  rw [dual_eq, e1, e2, e3, ← y2, ← z2]
  generalize √(⟪p, s⟫_ℝ * ⟪p, t⟫_ℝ) = α at *
  generalize √(⟪q, s⟫_ℝ * ⟪q, t⟫_ℝ) = β at *
  generalize root p s q t = Y at *
  generalize root p t q s = Z at *
  generalize ⟪p, q⟫_ℝ = c at *
  rw [x2]
  linear_combination (-4 * c * ⟪s, t⟫_ℝ) * ((c * T ^ 2) ^ 2 * α2 + β2 - 2 * (c * T ^ 2) * αβ + (c * T ^ 2) * (y2 + z2))

/-- Every placement has a parameter `T ≠ 0`. -/
theorem Four.param (H : Four p q s t) (P : Placement p q s t F G) : ∃ T r : ℝ, r ≠ 0 ∧ T ≠ 0 ∧ F 0 = r • par p q 1 T ∧
    dual s t (par p q 1 T) ≤ 0 := by
  have C := H.clean
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨T, r, r0, e⟩ := par_surj C.pq p0 C.pq' one_ne_zero (P.bases.f_ne 0) (P.data C).1 (C.no_meet F G P).1
  refine ⟨T, r, r0, ?_, e, ?_⟩
  · rintro rfl
    exact (C.no_meet F G P).2.1 r (by rw [e]; simp [par])
  · have := dual_nonpos (P.bases.g_ne 0) P.bases.xy (P.data C).2.1
    rw [e, dual_smul] at this
    by_contra hn
    linarith [mul_pos (sq_pos_of_ne_zero r0) (not_le.1 hn)]

/-- Every parameter with `dual ≤ 0` belongs to a placement. -/
theorem Four.place (H : Four p q s t) (hT : dual s t (par p q 1 T) ≤ 0) : ∃ F G, Placement p q s t F G ∧
    ∃ r : ℝ, r ≠ 0 ∧ F 0 = r • par p q 1 T := by
  obtain ⟨p0, -⟩ := H.ne
  have n := par_ne (k := 1) p0 H.clean.pq' T
  obtain ⟨y, y0, xy, hy⟩ := exists_second n hT
  obtain ⟨F, G, P, hF, -⟩ := exists_placement H.clean n y0 xy (par_con T) hy
  exact ⟨F, G, P, _, inv_ne_zero (norm_ne_zero_iff.2 n), hF⟩

theorem unit_bases (h : ∃ f g, TwoBases p q s t f g) : ∃ F G, Placement p q s t F G := by
  obtain ⟨f, g, B⟩ := h
  exact ⟨fun i => nz (f i), fun i => nz (g i), ⟨fun i => unit_ne (norm_nz (B.f_ne i)), fun i => unit_ne (norm_nz (B.g_ne i)),
    fun i j hij => inner_nz_zero (B.f_orth i j hij), fun i j hij => inner_nz_zero (B.g_orth i j hij), inner_nz_zero B.xy, perp_nz B.pu,
    perp_nz B.qv, perp_nz B.sw, perp_nz B.tz⟩, fun i => norm_nz (B.f_ne i), fun i => norm_nz (B.g_ne i)⟩

theorem blocks_iff_placement : Blocks p q s t ↔ ∃ F G, Placement p q s t F G :=
  ⟨unit_bases, fun ⟨F, G, P⟩ => ⟨F, G, P.bases⟩⟩

theorem sq_le {X Y Z : ℝ} (hX : 0 < X) : 2 * X ≤ |Y - Z| ↔ 4 * X ^ 2 ≤ (Y - Z) ^ 2 := by
  rw [← sq_abs (Y - Z), show 4 * X ^ 2 = (2 * X) ^ 2 by ring]
  exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).symm

/-- The best parameter. -/
theorem Four.best (H : Four p q s t) : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ,
    √(⟪p, s⟫_ℝ * ⟪p, t⟫_ℝ) * (⟪p, q⟫_ℝ * T ^ 2) - √(⟪q, s⟫_ℝ * ⟪q, t⟫_ℝ) = 0 ↔ T = T₀ ∨ T = -T₀ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.pos
  have h1 := Real.sqrt_pos.2 (mul_pos a3 a4)
  have h2 := Real.sqrt_pos.2 (mul_pos a5 a6)
  generalize √(⟪p, s⟫_ℝ * ⟪p, t⟫_ℝ) = α at *
  generalize √(⟪q, s⟫_ℝ * ⟪q, t⟫_ℝ) = β at *
  have h3 : 0 < β / (α * ⟪p, q⟫_ℝ) := by positivity
  refine ⟨√(β / (α * ⟪p, q⟫_ℝ)), Real.sqrt_pos.2 h3, fun T => ?_⟩
  rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt h3.le, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **The theorem** (sections 1 and 2): four different coplanar rays with positive inner products block two bases with `x ⟂ y` in the pairing
`pq | st` if and only if `|Y - Z| ≥ 2 X`. -/
theorem blocks_iff (H : Four p q s t) : Blocks p q s t ↔ 2 * root p q s t ≤ |root p s q t - root p t q s| := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.pos
  have x0 := (root_pos a1 a2).1
  have yz := add_pos (root_pos a3 a6).1 (root_pos a4 a5).1
  rw [blocks_iff_placement, sq_le x0]
  constructor
  · rintro ⟨F, G, P⟩
    obtain ⟨T, r, -, T0, -, hd⟩ := H.param P
    have k := H.key T
    have h1 := mul_nonpos_of_nonneg_of_nonpos a1.le hd
    rw [k] at h1
    by_contra hn
    have h2 : 0 < 4 * root p q s t ^ 2 - (root p s q t - root p t q s) ^ 2 := by linarith
    have T2 := sq_pos_of_ne_zero T0
    have h3 : 0 < (⟪p, q⟫_ℝ * T ^ 2) * (root p s q t + root p t q s) ^ 2 * (4 * root p q s t ^ 2 - (root p s q t - root p t q s) ^ 2) := by
      positivity
    have h4 : 0 ≤ 4 * root p q s t ^ 2 * (√(⟪p, s⟫_ℝ * ⟪p, t⟫_ℝ) * (⟪p, q⟫_ℝ * T ^ 2) - √(⟪q, s⟫_ℝ * ⟪q, t⟫_ℝ)) ^ 2 := by positivity
    linarith
  · intro h
    obtain ⟨T₀, T0, hT⟩ := H.best
    have k := H.key T₀
    rw [(hT T₀).2 (Or.inl rfl)] at k
    obtain ⟨F, G, P, -⟩ := H.place (T := T₀) (by
      have : 0 ≤ (⟪p, q⟫_ℝ * T₀ ^ 2) * (root p s q t + root p t q s) ^ 2 * ((root p s q t - root p t q s) ^ 2 - 4 * root p q s t ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      by_contra hn
      have := mul_pos a1 (not_le.1 hn)
      linarith)
    exact ⟨F, G, P⟩

/-! ### Equality -/

theorem mirror_inner (h1 : ‖h‖ = 1) (a b : E) : ⟪mirror h a, mirror h b⟫_ℝ = ⟪a, b⟫_ℝ := by
  simp only [mirror, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_self_one h1, real_inner_comm h a]
  ring

theorem mirror_fix {a : E} (ha : ⟪h, a⟫_ℝ = 0) : mirror h a = a := by simp [mirror, ha]

/-- The mirror image of a placement in the plane of the four rays is a placement. -/
theorem mirror_placement (h1 : ‖h‖ = 1) (hp : ⟪h, p⟫_ℝ = 0) (hq : ⟪h, q⟫_ℝ = 0) (hs : ⟪h, s⟫_ℝ = 0) (ht : ⟪h, t⟫_ℝ = 0)
    (P : Placement p q s t F G) : Placement p q s t (fun i => mirror h (F i)) (fun i => mirror h (G i)) := by
  have u : ∀ {a : E}, ‖a‖ = 1 → ‖mirror h a‖ = 1 := fun ha => norm_one_of (by rw [mirror_inner h1, inner_self_one ha])
  have c : ∀ {a b : E}, ⟪h, a⟫_ℝ = 0 → ⟪a, b⟫_ℝ = 0 → ⟪a, mirror h b⟫_ℝ = 0 := fun {a b} ha hb => by
    rw [← mirror_fix ha, mirror_inner h1, hb]
  have B := P.bases
  exact ⟨⟨fun i => unit_ne (u (P.F_unit i)), fun i => unit_ne (u (P.G_unit i)), fun i j hij => by rw [mirror_inner h1, B.f_orth i j hij],
    fun i j hij => by rw [mirror_inner h1, B.g_orth i j hij], by rw [mirror_inner h1, B.xy], c hp B.pu, c hq B.qv, c hs B.sw, c ht B.tz⟩,
    fun i => u (P.F_unit i), fun i => u (P.G_unit i)⟩

/-- **At equality there are exactly two placements** (as sets of six rays), mirror images in the plane of the four rays; `h` is a unit normal of
that plane. -/
theorem equality_two (H : Four p q s t) (h1 : ‖h‖ = 1) (hp : ⟪h, p⟫_ℝ = 0) (hq : ⟪h, q⟫_ℝ = 0) (hs : ⟪h, s⟫_ℝ = 0) (ht : ⟪h, t⟫_ℝ = 0)
    (e : 2 * root p q s t = |root p s q t - root p t q s|) : ∃ F G, Placement p q s t F G ∧
      Placement p q s t (fun i => mirror h (F i)) (fun i => mirror h (G i)) ∧
      ¬SameRays F G (fun i => mirror h (F i)) (fun i => mirror h (G i)) ∧
      ∀ F' G', Placement p q s t F' G' → SameRays F G F' G' ∨ SameRays (fun i => mirror h (F i)) (fun i => mirror h (G i)) F' G' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.pos
  have C := H.clean
  obtain ⟨p0, -⟩ := H.ne
  have x0 := (root_pos a1 a2).1
  have e2 : 4 * root p q s t ^ 2 - (root p s q t - root p t q s) ^ 2 = 0 := by rw [← sq_abs (root p s q t - _), ← e]; ring
  obtain ⟨T₀, T0, hT⟩ := H.best
  have k : ∀ T, ⟪p, q⟫_ℝ * dual s t (par p q 1 T) =
      4 * root p q s t ^ 2 * (√(⟪p, s⟫_ℝ * ⟪p, t⟫_ℝ) * (⟪p, q⟫_ℝ * T ^ 2) - √(⟪q, s⟫_ℝ * ⟪q, t⟫_ℝ)) ^ 2 := fun T => by
    rw [H.key T, e2]; ring
  have d0 : ∀ T, dual s t (par p q 1 T) ≤ 0 → T = T₀ ∨ T = -T₀ := fun T h => by
    have := mul_nonpos_of_nonneg_of_nonpos a1.le h
    rw [k] at this
    have h2 : 0 < 4 * root p q s t ^ 2 := by positivity
    refine (hT T).1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    exact le_antisymm (nonpos_of_mul_nonpos_right this h2) (sq_nonneg _)
  have z : dual s t (par p q 1 T₀) = 0 := by
    have := k T₀
    rw [(hT T₀).2 (Or.inl rfl)] at this
    exact (mul_eq_zero.1 (this.trans (by ring))).resolve_left a1.ne'
  have z' : dual s t (par p q 1 (-T₀)) = 0 := by
    have := k (-T₀)
    rw [(hT (-T₀)).2 (Or.inr rfl)] at this
    exact (mul_eq_zero.1 (this.trans (by ring))).resolve_left a1.ne'
  obtain ⟨F, G, P, r, r0, hF⟩ := H.place z.le
  have P' := mirror_placement h1 hp hq hs ht P
  -- the mirror image has the parameter `-T₀`
  obtain ⟨c, hc⟩ := along p0 C.pq' (unit_ne h1) (cr_l p q) (cr_r p q) hp hq
  have hF' : mirror h (F 0) = r • par p q 1 (-T₀) := by
    rw [hF]
    simp only [par, hc, mirror, real_inner_smul_right, inner_add_right, hp, hq, inner_self_one h1]
    module
  have same : ∀ {F G F' G' : Fin 3 → E}, Placement p q s t F G → Placement p q s t F' G' → dual s t (F 0) = 0 →
      (∃ r : ℝ, F' 0 = r • F 0) → SameRays F G F' G' := fun P P' hd h => by
    obtain ⟨S1, S2⟩ := same_rays C P P' hd h
    exact ⟨fun i => unit_sign (P.F_unit i) (P'.F_unit i) (S1 i), fun i => unit_sign (P.G_unit i) (P'.G_unit i) (S2 i)⟩
  have back : ∀ {T : ℝ} {a b : E} {r r' : ℝ}, r ≠ 0 → a = r • par p q 1 T → b = r' • par p q 1 T → ∃ c : ℝ, b = c • a :=
    fun {T a b r r'} r0 ha hb => ⟨r' * r⁻¹, by rw [ha, hb, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one]⟩
  refine ⟨F, G, P, P', fun S => ?_, fun F' G' Q => ?_⟩
  · have : ∃ c : ℝ, mirror h (F 0) = c • F 0 := by
      rcases S.1 0 with h | h
      · exact ⟨1, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by rw [neg_one_smul]; exact h⟩
    obtain ⟨c, hc⟩ := this
    rw [hF', hF, smul_smul] at hc
    have := par_inj (r := r⁻¹ * (c * r)) p0 C.pq' one_ne_zero (T := T₀) (T' := -T₀) (by
      rw [mul_smul, ← hc, smul_smul, inv_mul_cancel₀ r0, one_smul])
    linarith
  · obtain ⟨T, r', -, -, e', hd⟩ := H.param Q
    rcases d0 T hd with rfl | rfl
    · exact Or.inl (same P Q (by rw [hF, dual_smul, z, mul_zero]) (back r0 hF e'))
    · exact Or.inr (same P' Q (by show dual s t (mirror h (F 0)) = 0; rw [hF', dual_smul, z', mul_zero]) (back r0 hF' e'))

end ForcedProjections
