import OneCopy.Moves

/-! # The formula for the matrix (049zze, section 2) -/

open TriangleRules BowTies BalancedCuts Interval
open scoped Classical InnerProductSpace

namespace OneCopy

/-- Coordinates: `x` in the orthogonal frame `v`, `w = b q - e v`, `v × q`. -/
theorem expand (v0 v1 v2 q0 q1 q2 x0 x1 x2 : ℝ) :
    let b := v0 * v0 + v1 * v1 + v2 * v2
    let e := v0 * q0 + v1 * q1 + v2 * q2
    let m := b * (q0 * q0 + q1 * q1 + q2 * q2) - e ^ 2
    let xv := x0 * v0 + x1 * v1 + x2 * v2
    let xw := x0 * (b * q0 - e * v0) + x1 * (b * q1 - e * v1) + x2 * (b * q2 - e * v2)
    let xm := x0 * (v1 * q2 - v2 * q1) + x1 * (v2 * q0 - v0 * q2) + x2 * (v0 * q1 - v1 * q0)
    m * b * x0 = m * xv * v0 + xw * (b * q0 - e * v0) + b * xm * (v1 * q2 - v2 * q1) ∧
    m * b * x1 = m * xv * v1 + xw * (b * q1 - e * v1) + b * xm * (v2 * q0 - v0 * q2) ∧
    m * b * x2 = m * xv * v2 + xw * (b * q2 - e * v2) + b * xm * (v0 * q1 - v1 * q0) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The same for vectors. -/
theorem expand_vec (v q x : E) : (⟪v, v⟫_ℝ * ⟪q, q⟫_ℝ - ⟪v, q⟫_ℝ ^ 2) • (⟪v, v⟫_ℝ • x) = ((⟪v, v⟫_ℝ * ⟪q, q⟫_ℝ - ⟪v, q⟫_ℝ ^ 2) * ⟪x, v⟫_ℝ) • v +
    ⟪x, ⟪v, v⟫_ℝ • q - ⟪v, q⟫_ℝ • v⟫_ℝ • (⟪v, v⟫_ℝ • q - ⟪v, q⟫_ℝ • v) + (⟪v, v⟫_ℝ * ⟪x, BowTies.cross v q⟫_ℝ) • BowTies.cross v q := by
  obtain ⟨h0, h1, h2⟩ := expand (v 0) (v 1) (v 2) (q 0) (q 1) (q 2) (x 0) (x 1) (x 2)
  have ie : ∀ a b : E, ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  simp only [ie]
  ext i; fin_cases i
  · simp [BowTies.cross]; linarith
  · simp [BowTies.cross]; linarith
  · simp [BowTies.cross]; linarith

theorem cross_sq (v q : E) : ⟪BowTies.cross v q, BowTies.cross v q⟫_ℝ = ⟪v, v⟫_ℝ * ⟪q, q⟫_ℝ - ⟪v, q⟫_ℝ ^ 2 := by
  have ie : ∀ a b : E, ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  simp only [ie, BowTies.cross]; simp; ring

theorem cross_add_smul (z u n : E) (r s : ℝ) : BowTies.cross z (r • u + s • n) = r • BowTies.cross z u + s • BowTies.cross z n := by
  ext i; fin_cases i <;> simp [BowTies.cross] <;> ring

theorem cross_cross (z p : E) : BowTies.cross z (BowTies.cross z p) = -(⟪z, z⟫_ℝ • p - ⟪z, p⟫_ℝ • z) := by
  have ie : ∀ a b : E, ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  simp only [ie]
  ext i; fin_cases i <;> simp [BowTies.cross] <;> ring

theorem cross_u (z p : E) : BowTies.cross z (⟪z, z⟫_ℝ • p - ⟪z, p⟫_ℝ • z) = ⟪z, z⟫_ℝ • BowTies.cross z p := by
  have ie : ∀ a b : E, ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  simp only [ie]
  ext i; fin_cases i <;> simp [BowTies.cross] <;> ring

/-- **The orthogonal maps with `V v = ρ z`, `ρ > 0`, and `p ⊥ V q`**: the image of every vector. -/
theorem image_formula (V : E ≃ₗᵢ[ℝ] E) {z p v q : E} {ρ : ℝ} (hρ : 0 < ρ) (hV : V v = ρ • z) (ho : ⟪p, V q⟫_ℝ = 0) {a d b e l m r : ℝ} (ea : a = ⟪z, z⟫_ℝ) (ed : d = ⟪z, p⟫_ℝ) (eb : b = ⟪v, v⟫_ℝ) (ee : e = ⟪v, q⟫_ℝ)
    (el : l = a * ⟪p, p⟫_ℝ - d ^ 2) (em : m = b * ⟪q, q⟫_ℝ - e ^ 2) (er : r = -d * e / (b * l)) (a0 : 0 < a) (b0 : 0 < b) (l0 : 0 < l) (m0 : 0 < m) :
    ρ = √(b / a) ∧ ∃ s ε : ℝ, s ^ 2 = a * m / (b ^ 2 * l) - a * r ^ 2 ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ x : E, V x = ρ • ((⟪x, v⟫_ℝ / b) • z + (⟪x, b • q - e • v⟫_ℝ / m) • (r • (a • p - d • z) + s • BowTies.cross z p) +
        (ε * √(b / a) * ⟪x, BowTies.cross v q⟫_ℝ / m) • ((a * r) • BowTies.cross z p - s • (a • p - d • z))) := by
  have sy : ∀ x y : E, ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := fun x y => real_inner_comm _ _
  have h1 : ρ ^ 2 * a = b := by
    have := V.inner_map_map v v
    rw [hV, inner_smul_left, inner_smul_right, ← ea, ← eb] at this
    simp only [conj_trivial] at this
    linarith
  have hr : ρ = √(b / a) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) hρ.le]
    field_simp; linarith
  refine ⟨hr, ?_⟩
  set u := a • p - d • z with hu
  set n := BowTies.cross z p with hn
  set w := b • q - e • v with hw
  set c := BowTies.cross v q with hc
  -- lengths and right angles
  have zu : ⟪z, u⟫_ℝ = 0 := by rw [hu, inner_sub_right, inner_smul_right, inner_smul_right, ← ed, ← ea]; ring
  have zn : ⟪z, n⟫_ℝ = 0 := by rw [sy, hn]; exact cross_orth_left z p
  have pn : ⟪p, n⟫_ℝ = 0 := by rw [sy, hn]; exact cross_orth_right z p
  have un : ⟪u, n⟫_ℝ = 0 := by rw [hu, inner_sub_left, inner_smul_left, inner_smul_left, pn, zn]; simp
  have nn : ⟪n, n⟫_ℝ = l := by rw [hn, cross_sq, el, ← ea, ← ed]
  have uu : ⟪u, u⟫_ℝ = a * l := by
    rw [hu, inner_sub_left, inner_smul_left, inner_smul_left, ← hu, zu, hu, inner_sub_right, inner_smul_right, inner_smul_right, sy p z, ← ed, el]; simp only [conj_trivial]; ring
  have vw : ⟪v, w⟫_ℝ = 0 := by rw [hw, inner_sub_right, inner_smul_right, inner_smul_right, ← ee, ← eb]; ring
  have ww : ⟪w, w⟫_ℝ = b * m := by
    rw [hw, inner_sub_left, inner_smul_left, inner_smul_left, ← hw, vw, hw, inner_sub_right, inner_smul_right, inner_smul_right, sy q v, ← ee, em]; simp only [conj_trivial]; ring
  have cc : ⟪c, c⟫_ℝ = m := by rw [hc, cross_sq, em, ← eb, ← ee]
  have vc : ⟪v, c⟫_ℝ = 0 := by rw [sy, hc]; exact cross_orth_left v q
  have qc : ⟪q, c⟫_ℝ = 0 := by rw [sy, hc]; exact cross_orth_right v q
  have wc : ⟪w, c⟫_ℝ = 0 := by rw [hw, inner_sub_left, inner_smul_left, inner_smul_left, qc, vc]; simp
  have onZ : ∀ x, ⟪v, x⟫_ℝ = 0 → ⟪V x, z⟫_ℝ = 0 := fun x h => by
    have := V.inner_map_map v x
    rw [h, hV, inner_smul_left] at this
    rw [sy]; exact (mul_eq_zero.1 this).resolve_left (by simpa using hρ.ne')
  -- the image of `w`
  have Vw : V w = b • V q - (e * ρ) • z := by rw [hw, map_sub, map_smul, map_smul, hV, smul_smul]
  have wz := onZ w vw
  have wu : ⟪V w, u⟫_ℝ = -(a * e * ρ * d) := by
    rw [hu, inner_sub_right, inner_smul_right, inner_smul_right, wz, Vw, inner_sub_left, inner_smul_left, inner_smul_left, sy (V q) p, ho, ← ed]; simp only [conj_trivial]; ring
  have ex := expand_vec z p (V w)
  rw [← ea, ← ed, ← el, wz, ← hu, ← hn, wu] at ex
  obtain ⟨s, hs⟩ : ∃ s, s = ⟪V w, n⟫_ℝ / (l * ρ * b) := ⟨_, rfl⟩
  have Vw' : V w = (ρ * b) • (r • u + s • n) := by
    have la : l * a ≠ 0 := by positivity
    have : (l * a) • V w = (l * a) • ((ρ * b) • (r • u + s • n)) := by
      rw [mul_smul, ex, mul_zero, zero_smul, zero_add, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      congr 2
      · rw [er]; field_simp
      · rw [hs]; field_simp
    exact smul_right_injective _ la this
  have hs2 : s ^ 2 = a * m / (b ^ 2 * l) - a * r ^ 2 := by
    have h2 := V.inner_map_map w w
    rw [ww, Vw', inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right] at h2
    simp only [inner_smul_left, inner_smul_right, uu, nn, un, sy n u, conj_trivial] at h2
    have h3 : ρ ^ 2 * b ^ 2 * l * (a * r ^ 2 + s ^ 2) = b * m := by linarith
    have h4 : b * (b ^ 2 * l * (a * r ^ 2 + s ^ 2)) = b * (a * m) := by
      calc _ = a * (ρ ^ 2 * b ^ 2 * l * (a * r ^ 2 + s ^ 2)) := by rw [← h1]; ring
        _ = _ := by rw [h3]; ring
    have h5 := mul_left_cancel₀ b0.ne' h4
    rw [eq_sub_iff_add_eq, eq_div_iff (by positivity)]
    linarith
  -- the image of `v × q`
  have cz' := onZ c vc
  have cw : ⟪V c, V w⟫_ℝ = 0 := by rw [V.inner_map_map, sy, wc]
  have hcr : BowTies.cross z (V w) = (ρ * b) • ((a * r) • n - s • u) := by
    have : BowTies.cross z ((ρ * b) • (r • u + s • n)) = (ρ * b) • BowTies.cross z (r • u + s • n) := by
      ext i; fin_cases i <;> simp [BowTies.cross] <;> ring
    rw [Vw', this, cross_add_smul, hn, cross_cross, hu, ea, ed, cross_u, smul_neg, ← sub_eq_add_neg, smul_smul, mul_comm r]
  have ex2 := expand_vec z (V w) (V c)
  have zw : ⟪z, V w⟫_ℝ = 0 := by rw [sy, wz]
  rw [cz', zw, V.inner_map_map, ww, ← ea, zero_smul, sub_zero, inner_smul_right, cw, hcr] at ex2
  simp only [mul_zero, zero_smul, zero_add] at ex2
  set y := (a * r) • n - s • u with hy
  have yy : ⟪y, y⟫_ℝ = a ^ 2 * m / b ^ 2 := by
    rw [hy, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, uu, nn, un, sy n u, conj_trivial]
    have : a * r * (a * r * l) - s * 0 - (s * 0 - s * (s * (a * l))) = a * l * (a * r ^ 2 + s ^ 2) := by ring
    have h6 : a * r ^ 2 + s ^ 2 = a * m / (b ^ 2 * l) := by rw [hs2]; ring
    calc _ = a * l * (a * r ^ 2 + s ^ 2) := by ring
      _ = _ := by rw [h6]; field_simp
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, V c = κ • y := by
    refine ⟨(a * (b * m) * a)⁻¹ * (a * (⟪V c, (ρ * b) • y⟫_ℝ) * (ρ * b)), ?_⟩
    have ab : a * (b * m) * a ≠ 0 := by positivity
    apply smul_right_injective _ ab
    show (a * (b * m) * a) • V c = (a * (b * m) * a) • _
    rw [smul_smul, mul_inv_cancel_left₀ ab]
    rw [smul_smul] at ex2
    have : (a * (b * m) - 0 ^ 2) * a = a * (b * m) * a := by ring
    rw [this] at ex2
    rw [ex2]; simp only [smul_smul]
  have hκ2 : κ ^ 2 = b ^ 2 / a ^ 2 := by
    have h2 := V.inner_map_map c c
    rw [cc, hκ, inner_smul_left, inner_smul_right, yy] at h2
    simp only [conj_trivial] at h2
    rw [eq_div_iff (by positivity)]
    have h3 : κ ^ 2 * (a ^ 2 * m / b ^ 2) = m := by linarith
    have : κ ^ 2 * a ^ 2 * m = b ^ 2 * m := by
      calc _ = b ^ 2 * (κ ^ 2 * (a ^ 2 * m / b ^ 2)) := by field_simp
        _ = _ := by rw [h3]
    exact mul_right_cancel₀ m0.ne' this
  have kk : κ = b / a ∨ κ = -(b / a) := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hκ2]; ring)
  have rr : ρ * √(b / a) = b / a := by rw [hr]; exact Real.mul_self_sqrt (by positivity)
  obtain ⟨ε, hε, ek⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ κ = ρ * (ε * √(b / a)) := by
    rcases kk with k | k
    · exact ⟨1, Or.inl rfl, by linear_combination k - rr⟩
    · exact ⟨-1, Or.inr rfl, by linear_combination k + rr⟩
  refine ⟨s, ε, hs2, hε, fun x => ?_⟩
  have ex3 := congrArg V (expand_vec v q x)
  rw [← eb, ← ee, ← em, ← hw, ← hc] at ex3
  simp only [map_add, map_smul] at ex3
  rw [hV, Vw', hκ, ek] at ex3
  have mb : m * b ≠ 0 := by positivity
  apply smul_right_injective _ mb
  show (m * b) • V x = (m * b) • _
  rw [mul_smul, ex3]
  match_scalars <;> field_simp

theorem coord (z : ℤ × ℤ × ℤ) (i : Fin 3) : toE z i = cz z i := by fin_cases i <;> simp [toE, cz]

theorem toE_cross (z p : ℤ × ℤ × ℤ) : toE (crossZ z p) = BowTies.cross (toE z) (toE p) := by ext i; fin_cases i <;> simp [toE, crossZ, BowTies.cross]

/-- **Every orthogonal map of the first or second description is one of the matrices of its pair.** -/
theorem fromPair (V : E ≃ₗᵢ[ℝ] E) {z p v q : ℤ × ℤ × ℤ} {ρ : ℝ} (hρ : 0 < ρ) (hV : V (toE v) = ρ • toE z) (ho : ⟪toE p, V (toE q)⟫_ℝ = 0)
    (h : 0 < dotZ z z ∧ 0 < dotZ v v ∧ 0 < dotZ z z * dotZ p p - dotZ z p ^ 2 ∧ 0 < dotZ v v * dotZ q q - dotZ v q ^ 2) : FromPair z p v q V := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have c : ∀ {a : ℤ}, 0 < a → (0 : ℝ) < a := fun h => by exact_mod_cast h
  obtain ⟨hr, s, ε, hs, hε, H⟩ := image_formula V hρ hV ho (inner_toE z z).symm (inner_toE z p).symm (inner_toE v v).symm (inner_toE v q).symm (l := dotZ z z * dotZ p p - (dotZ z p) ^ 2) (m := dotZ v v * dotZ q q - (dotZ v q) ^ 2)
    (by rw [inner_toE]) (by rw [inner_toE]) rfl (c h1) (c h2) (by exact_mod_cast h3) (by exact_mod_cast h4)
  refine ⟨s, ε, hs, hε, fun i j => ?_⟩
  rw [mat, H, hr]
  have si : ∀ y : E, ⟪(EuclideanSpace.single j 1 : E), y⟫_ℝ = y j := fun y => by simp [EuclideanSpace.inner_single_left]
  simp only [si]
  have e1 : (BowTies.cross (toE z) (toE p)) i = cz (crossZ z p) i := by rw [← toE_cross, coord]
  have e2 : (BowTies.cross (toE v) (toE q)) j = cz (crossZ v q) j := by rw [← toE_cross, coord]
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, e1, e2, coord, formula]
  ring

end OneCopy
