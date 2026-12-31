import ThreeTerminals.Hand
import ThreeTerminals.Cubic

/-! # The fifteen rays are rigid (section 5)

Only the 27 right angles of the graph are used, and "different rays". -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace ThreeTerminals

/-! ### Changing the signs of the axes -/

/-- The orthogonal map that changes the sign of the coordinates `i` with `p i = true`. -/
noncomputable def flip (p : Fin 3 → Bool) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => if p i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

noncomputable def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
theorem sgn_ne (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

theorem flip_v3 (p : Fin 3 → Bool) (a b c : ℝ) : flip p (v3 a b c) = v3 (sgn (p 0) * a) (sgn (p 1) * b) (sgn (p 2) * c) := by
  ext i
  fin_cases i
  · cases h : p 0 <;> simp [flip, v3, sgn, h]
  · cases h : p 1 <;> simp [flip, v3, sgn, h]
  · cases h : p 2 <;> simp [flip, v3, sgn, h]

theorem exists_sgn {c : ℝ} (hc : c ≠ 0) : ∃ b, 0 < sgn b * c := by
  rcases lt_or_gt_of_ne hc with h | h
  · exact ⟨true, by simp [sgn, h]⟩
  · exact ⟨false, by simp [sgn, h]⟩

theorem Dir.flip {w : E} {a b c : ℝ} (h : Dir w (v3 a b c)) (p : Fin 3 → Bool) :
    Dir (flip p w) (v3 (sgn (p 0) * a) (sgn (p 1) * b) (sgn (p 2) * c)) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, hr, by rw [map_smul, flip_v3]⟩

theorem Dir.scale {w m m' : E} (h : Dir w m) {s : ℝ} (hs : s ≠ 0) (e : m = s • m') : Dir w m' := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r * s, mul_ne_zero hr hs, by rw [e, smul_smul]⟩

/-! ### The inequality -/

/-- With `c` the largest: dividing the first equation by the second. -/
theorem all_equal' {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a * b * (1 + b ^ 2) = c * (1 + a ^ 2 + b ^ 2))
    (h2 : b * c * (1 + c ^ 2) = a * (1 + b ^ 2 + c ^ 2)) (ac : a ≤ c) (bc : b ≤ c) : a = c ∧ b = c := by
  have k : c ^ 2 * (1 + a ^ 2 + b ^ 2) * (1 + c ^ 2) = a ^ 2 * (1 + b ^ 2 + c ^ 2) * (1 + b ^ 2) := by
    have : b * (c ^ 2 * (1 + a ^ 2 + b ^ 2) * (1 + c ^ 2)) = b * (a ^ 2 * (1 + b ^ 2 + c ^ 2) * (1 + b ^ 2)) := by
      linear_combination c * (1 + a ^ 2 + b ^ 2) * h2 - a * (1 + b ^ 2 + c ^ 2) * h1
    exact mul_left_cancel₀ hb.ne' this
  have a2 : a ^ 2 ≤ c ^ 2 := by gcongr
  have b2 : b ^ 2 ≤ c ^ 2 := by gcongr
  have p1 : a ^ 2 * (1 + b ^ 2 + c ^ 2) ≤ c ^ 2 * (1 + a ^ 2 + b ^ 2) := by nlinarith [mul_nonneg (sub_nonneg.2 a2) (sq_nonneg b)]
  have p0 : 0 < a ^ 2 * (1 + b ^ 2 + c ^ 2) := by positivity
  -- both factors must be equal
  have q1 : b ^ 2 = c ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 p1) (by positivity : 0 ≤ 1 + c ^ 2), mul_nonneg p0.le (sub_nonneg.2 b2)]
  have q2 : a ^ 2 = c ^ 2 := by
    rw [q1] at k
    have : (c ^ 2 - a ^ 2) * ((1 + c ^ 2) * (1 + c ^ 2)) = 0 := by linear_combination k
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (by positivity)
  exact ⟨(sq_eq_sq₀ ha.le hc.le).1 q2, (sq_eq_sq₀ hb.le hc.le).1 q1⟩

/-- **The three cyclic equations have only the solution `a = b = c`.** -/
theorem all_equal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a * b * (1 + b ^ 2) = c * (1 + a ^ 2 + b ^ 2))
    (h2 : b * c * (1 + c ^ 2) = a * (1 + b ^ 2 + c ^ 2)) (h3 : c * a * (1 + a ^ 2) = b * (1 + c ^ 2 + a ^ 2)) : a = b ∧ b = c := by
  rcases le_total a b with ab | ab <;> rcases le_total b c with bc | bc <;> rcases le_total a c with ac | ac
  · have := all_equal' ha hb hc h1 h2 ac bc; exact ⟨this.1.trans this.2.symm, this.2⟩
  · have := all_equal' ha hb hc h1 h2 (ab.trans bc) bc; exact ⟨this.1.trans this.2.symm, this.2⟩
  · have := all_equal' hc ha hb h3 h1 bc ab; exact ⟨this.2, this.1.symm⟩
  · have := all_equal' hc ha hb h3 h1 bc ab; exact ⟨this.2, this.1.symm⟩
  · have := all_equal' ha hb hc h1 h2 ac bc; exact ⟨this.1.trans this.2.symm, this.2⟩
  · have := all_equal' hb hc ha h2 h3 ab ac; exact ⟨this.1.symm, this.1.trans this.2.symm⟩
  · have := all_equal' hb hc ha h2 h3 ab (bc.trans ab); exact ⟨this.1.symm, this.1.trans this.2.symm⟩
  · have := all_equal' hb hc ha h2 h3 ab ac; exact ⟨this.1.symm, this.1.trans this.2.symm⟩

/-! ### The theorem -/

/-- **Rigidity.**  Fifteen rays with the right angles of the graph are the rays `x15 r` with the root `r` of the cubic, up to an
orthogonal map and the lengths; label by label. -/
theorem rigid15 {y : Fin 15 → E} (h' : Fits r15 y) :
    ∃ r, IsRoot r ∧ ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i, ∃ s : ℝ, s ≠ 0 ∧ y i = s • L (x15 r i) := by
  -- a frame in which b and c are positive
  obtain ⟨L, a, b, c, ha, hb, hc, d0, d1, d2, d3, d5, d7⟩ : ∃ (L : E ≃ₗᵢ[ℝ] E) (a b c : ℝ), a ≠ 0 ∧ 0 < b ∧ 0 < c ∧
      Dir (L (y 0)) (v3 1 0 0) ∧ Dir (L (y 1)) (v3 0 1 0) ∧ Dir (L (y 2)) (v3 0 0 1) ∧ Dir (L (y 3)) (v3 0 1 a) ∧
      Dir (L (y 5)) (v3 b 0 1) ∧ Dir (L (y 7)) (v3 1 c 0) := by
    obtain ⟨L, d0, d1, d2⟩ := h'.frame 0 1 2 rfl rfl rfl
    have h := h'.map L
    obtain ⟨a, ha, d3⟩ := h.plane0 (k := 3) d0 d1 d2 (by decide) (by decide) rfl
    obtain ⟨b, hb, d5⟩ := h.plane1 (k := 5) d0 d1 d2 (by decide) (by decide) rfl
    obtain ⟨c, hc, d7⟩ := h.plane2 (k := 7) d0 d1 d2 (by decide) (by decide) rfl
    obtain ⟨p, hp⟩ := exists_sgn hb
    obtain ⟨q, hq⟩ := exists_sgn hc
    have pp := sgn_sq p
    have qq := sgn_sq q
    refine ⟨L.trans (flip ![false, q, p]), sgn q * sgn p * a, sgn p * b, sgn q * c,
      mul_ne_zero (mul_ne_zero (sgn_ne _) (sgn_ne _)) ha, hp, hq, (d0.flip ![false, q, p]).scale one_ne_zero ?_,
      (d1.flip ![false, q, p]).scale (sgn_ne q) ?_, (d2.flip ![false, q, p]).scale (sgn_ne p) ?_,
      (d3.flip ![false, q, p]).scale (sgn_ne q) ?_, (d5.flip ![false, q, p]).scale (sgn_ne p) ?_,
      (d7.flip ![false, q, p]).scale one_ne_zero ?_⟩ <;> rw [smul_v3] <;> congr 1 <;>
      simp only [Matrix.cons_val, show sgn false = 1 from rfl] <;> first
        | ring1
        | (linear_combination -(sgn p * a) * qq)
        | (linear_combination -b * pp)
  have h := h'.map L
  have d4 := h.step (k := 4) (m := v3 0 (-a) 1) d0 d3 (by decide) rfl rfl (v3_ne2 one_ne_zero) (by o3) (by o3)
  have d6 := h.step (k := 6) (m := v3 1 0 (-b)) d1 d5 (by decide) rfl rfl (v3_ne0 one_ne_zero) (by o3) (by o3)
  have d8 := h.step (k := 8) (m := v3 (-c) 1 0) d2 d7 (by decide) rfl rfl (v3_ne1 one_ne_zero) (by o3) (by o3)
  have d10 := h.step (k := 10) (m := v3 b (-a) 1) d3 d6 (by decide) rfl rfl (v3_ne2 one_ne_zero) (by o3) (by o3)
  have d12 := h.step (k := 12) (m := v3 1 c (-b)) d5 d8 (by decide) rfl rfl (v3_ne0 one_ne_zero) (by o3) (by o3)
  have d14 := h.step (k := 14) (m := v3 (-c) 1 a) d7 d4 (by decide) rfl rfl (v3_ne1 one_ne_zero) (by o3) (by o3)
  have d9 := h.step (k := 9) (m := v3 (1 + a ^ 2) (a * b) (-b)) d3 d10 (by decide) rfl rfl (v3_ne0 (by positivity)) (by o3) (by o3)
  have d11 := h.step (k := 11) (m := v3 (-c) (1 + b ^ 2) (b * c)) d5 d12 (by decide) rfl rfl (v3_ne1 (by positivity)) (by o3) (by o3)
  have d13 := h.step (k := 13) (m := v3 (c * a) (-a) (1 + c ^ 2)) d7 d14 (by decide) rfl rfl (v3_ne2 (by positivity)) (by o3) (by o3)
  have e1 := h.dot d9 d11 rfl
  have e2 := h.dot d11 d13 rfl
  have e3 := h.dot d9 d13 rfl
  have e1 : a * b * (1 + b ^ 2) = c * (1 + a ^ 2 + b ^ 2) := by linear_combination e1
  have e2 : b * c * (1 + c ^ 2) = a * (1 + b ^ 2 + c ^ 2) := by linear_combination e2
  have e3 : c * a * (1 + a ^ 2) = b * (1 + c ^ 2 + a ^ 2) := by linear_combination e3
  have ha' : 0 < a := by
    have : 0 < a * (b * (1 + b ^ 2)) := by rw [← mul_assoc, e1]; positivity
    exact pos_of_mul_pos_left this (by positivity)
  obtain ⟨rfl, rfl⟩ := all_equal ha' hb hc e1 e2 e3
  refine ⟨a, ?_, L.symm, fun i => ?_⟩
  · have : a * (a ^ 3 - 2 * a ^ 2 + a - 1) = 0 := by linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left ha
  · have key : Dir (L (y i)) (x15 a i) := by
      have e : ∀ {w m m' : E}, Dir w m → m' = m → Dir w m' := fun h e => e ▸ h
      fin_cases i
      · exact d0
      · exact d1
      · exact d2
      · exact d3
      · exact d4
      · exact e d5 (by ext j; fin_cases j <;> rfl)
      · exact e d6 (by ext j; fin_cases j <;> rfl)
      · exact e d7 (by ext j; fin_cases j <;> rfl)
      · exact e d8 (by ext j; fin_cases j <;> rfl)
      · exact e d9 (by ext j; fin_cases j <;> simp [x15, v3]; ring)
      · exact d10
      · exact e d11 (by ext j; fin_cases j <;> simp [x15, v3, cyc]; ring)
      · exact e d12 (by ext j; fin_cases j <;> rfl)
      · exact e d13 (by ext j; fin_cases j <;> simp [x15, v3, cyc]; ring)
      · exact e d14 (by ext j; fin_cases j <;> rfl)
    obtain ⟨s, hs, e⟩ := key
    exact ⟨s, hs, by rw [← map_smul, ← e, L.symm_apply_apply]⟩

end ThreeTerminals
