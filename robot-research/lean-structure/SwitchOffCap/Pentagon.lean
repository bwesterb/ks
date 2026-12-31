import SwitchOffCap.Statement

/-! # The pentagon rule (065, section 1) and the pattern of 056bt, section 2: identities -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open Exchange Cutting
open BowTies (cross inner_coord perp_unique cross_orth_left cross_orth_right)

namespace SwitchOffCap

theorem sy {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪b, a⟫_ℝ = 0 := by rwa [real_inner_comm]

theorem self_ne {a : E} (h : a ≠ 0) : ⟪a, a⟫_ℝ ≠ 0 := fun e => h (inner_self_eq_zero.1 e)

theorem self_pos {a : E} (h : a ≠ 0) : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.2 h

/-- The dot product of two cross products. -/
theorem inner_cross (a b c d : E) : ⟪cross a b, cross c d⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ := by
  simp only [inner_coord]; simp [cross]; ring

/-- The product of two determinants is the determinant of the dot products. -/
theorem det_mul (a b c u v w : E) : ⟪cross a b, c⟫_ℝ * ⟪cross u v, w⟫_ℝ =
    ⟪a, u⟫_ℝ * (⟪b, v⟫_ℝ * ⟪c, w⟫_ℝ - ⟪b, w⟫_ℝ * ⟪c, v⟫_ℝ) - ⟪a, v⟫_ℝ * (⟪b, u⟫_ℝ * ⟪c, w⟫_ℝ - ⟪b, w⟫_ℝ * ⟪c, u⟫_ℝ)
      + ⟪a, w⟫_ℝ * (⟪b, u⟫_ℝ * ⟪c, v⟫_ℝ - ⟪b, v⟫_ℝ * ⟪c, u⟫_ℝ) := by
  simp only [inner_coord]; simp [cross]; ring

theorem cross_cross (a b : E) : cross a (cross a b) = ⟪a, b⟫_ℝ • a - ⟪a, a⟫_ℝ • b := by
  simp only [inner_coord]; ext i; fin_cases i <;> simp [cross] <;> ring

theorem cross_smul (a b : E) (r : ℝ) : cross a (r • b) = r • cross a b := by
  ext i; fin_cases i <;> simp [cross] <;> ring

variable {a b c d e P Q R : E}

/-- `a, b` independent, `p ⊥ a, b`: then `a × b` is a multiple of `p`. -/
theorem cross_eq (ha : a ≠ 0) (hb : ∀ r : ℝ, b ≠ r • a) (hP : P ≠ 0) (h1 : ⟪P, a⟫_ℝ = 0) (h2 : ⟪P, b⟫_ℝ = 0) : ∃ r : ℝ, cross a b = r • P :=
  perp_unique ha hP hb h1 h2 (cross_orth_left a b) (cross_orth_right a b)

/-- **The five diagonals of a ring of five right angles**: the product of the dot products is positive.  (So the rays can be oriented with all five
positive.) -/
theorem diagonals_pos (hc : c ≠ 0) (hd : d ≠ 0) (ce' : ∀ r : ℝ, e ≠ r • c)
    (ab : ⟪a, b⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (cd : ⟪c, d⟫_ℝ = 0) (de : ⟪d, e⟫_ℝ = 0) (ea : ⟪e, a⟫_ℝ = 0)
    (ac : ⟪a, c⟫_ℝ ≠ 0) (be : ⟪b, e⟫_ℝ ≠ 0) (ce : ⟪c, e⟫_ℝ ≠ 0) :
    0 < ⟪a, c⟫_ℝ * ⟪a, d⟫_ℝ * ⟪b, d⟫_ℝ * ⟪b, e⟫_ℝ * ⟪c, e⟫_ℝ := by
  obtain ⟨r, hr⟩ := cross_eq hc ce' hd (sy cd) de
  have k := det_mul c e a c e b
  rw [hr, real_inner_smul_left, real_inner_smul_left, real_inner_comm a d, real_inner_comm b d, real_inner_comm c e, ab, sy ea,
    sy bc, real_inner_comm b e] at k
  have k' : r ^ 2 * (⟪a, d⟫_ℝ * ⟪b, d⟫_ℝ) = ⟪a, c⟫_ℝ * ⟪c, e⟫_ℝ * ⟪b, e⟫_ℝ := by
    linear_combination k
  have h0 : ⟪a, c⟫_ℝ * ⟪c, e⟫_ℝ * ⟪b, e⟫_ℝ ≠ 0 := mul_ne_zero (mul_ne_zero ac ce) be
  have h1 : 0 < r ^ 2 * (⟪a, c⟫_ℝ * ⟪a, d⟫_ℝ * ⟪b, d⟫_ℝ * ⟪b, e⟫_ℝ * ⟪c, e⟫_ℝ) := by
    have : r ^ 2 * (⟪a, c⟫_ℝ * ⟪a, d⟫_ℝ * ⟪b, d⟫_ℝ * ⟪b, e⟫_ℝ * ⟪c, e⟫_ℝ) = (⟪a, c⟫_ℝ * ⟪c, e⟫_ℝ * ⟪b, e⟫_ℝ) ^ 2 := by
      rw [pow_two (_ * _ * _)]; nth_rw 1 [← k']; ring
    rw [this]; positivity
  exact pos_of_mul_pos_right h1 (sq_nonneg r)

/-- **Three normals that are not consecutive** (`ab`, `bc`, `de`) in a ring of five right angles: the product of their mutual dot products is negative,
so no orientation makes all three positive. -/
theorem three_negative (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (ab' : ∀ r : ℝ, b ≠ r • a) (bc' : ∀ r : ℝ, c ≠ r • b)
    (de' : ∀ r : ℝ, e ≠ r • d) (ce' : ∀ r : ℝ, e ≠ r • c)
    (ab : ⟪a, b⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (cd : ⟪c, d⟫_ℝ = 0) (de : ⟪d, e⟫_ℝ = 0) (ea : ⟪e, a⟫_ℝ = 0)
    (ac : ⟪a, c⟫_ℝ ≠ 0) (be : ⟪b, e⟫_ℝ ≠ 0) (ce : ⟪c, e⟫_ℝ ≠ 0)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) (Pa : ⟪P, a⟫_ℝ = 0) (Pb : ⟪P, b⟫_ℝ = 0) (Qb : ⟪Q, b⟫_ℝ = 0) (Qc : ⟪Q, c⟫_ℝ = 0)
    (Rd : ⟪R, d⟫_ℝ = 0) (Re : ⟪R, e⟫_ℝ = 0) : ⟪P, Q⟫_ℝ * ⟪P, R⟫_ℝ * ⟪Q, R⟫_ℝ < 0 := by
  obtain ⟨p, hp⟩ := cross_eq ha ab' hP Pa Pb
  obtain ⟨q, hq⟩ := cross_eq hb bc' hQ Qb Qc
  obtain ⟨r, hr⟩ := cross_eq hd de' hR Rd Re
  have h := diagonals_pos hc hd ce' ab bc cd de ea ac be ce
  have h1 := inner_cross a b b c
  have h2 := inner_cross a b d e
  have h3 := inner_cross b c d e
  rw [hp, hq, real_inner_smul_left, real_inner_smul_right, ab, zero_mul, zero_sub] at h1
  rw [hp, hr, real_inner_smul_left, real_inner_smul_right, sy ea, zero_mul, sub_zero] at h2
  rw [hq, hr, real_inner_smul_left, real_inner_smul_right, cd, mul_zero, sub_zero] at h3
  have k : (p * q * r) ^ 2 * (⟪P, Q⟫_ℝ * ⟪P, R⟫_ℝ * ⟪Q, R⟫_ℝ) =
      -(⟪b, b⟫_ℝ * (⟪a, c⟫_ℝ * ⟪a, d⟫_ℝ * ⟪b, d⟫_ℝ * ⟪b, e⟫_ℝ * ⟪c, e⟫_ℝ)) := by
    calc _ = (p * (q * ⟪P, Q⟫_ℝ)) * (p * (r * ⟪P, R⟫_ℝ)) * (q * (r * ⟪Q, R⟫_ℝ)) := by ring
      _ = _ := by rw [h1, h2, h3]; ring
  have k2 := mul_pos (self_pos hb) h
  by_contra n
  have := mul_nonneg (sq_nonneg (p * q * r)) (not_lt.1 n)
  linarith

/-- **056bt, section 2**: `X ⊥ v, p, a, a'`, `Y ⊥ w, q, b, b'`, `v ⊥ p`, `a ⊥ a'`, `w ⊥ q`, `b ⊥ b'`, `v ⊥ w`, `a' ⊥ q`, `b' ⊥ p`.  Then `a` and `b`
are not at a right angle.  (Here only what makes the formula nonzero is asked: `Y·v`, `X·w` are not 0.) -/
theorem five_bases {X Y v p a a' w q b b' : E} (hX : X ≠ 0) (hY : Y ≠ 0) (hp : p ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (hq : q ≠ 0) (hb : b ≠ 0)
    (hb' : b' ≠ 0) (Xv' : ∀ r : ℝ, v ≠ r • X) (Xa' : ∀ r : ℝ, a' ≠ r • X) (Xq' : ∀ r : ℝ, q ≠ r • X) (Yw' : ∀ r : ℝ, w ≠ r • Y)
    (Yb' : ∀ r : ℝ, b' ≠ r • Y) (Yp' : ∀ r : ℝ, p ≠ r • Y)
    (Xv : ⟪X, v⟫_ℝ = 0) (Xp : ⟪X, p⟫_ℝ = 0) (vp : ⟪v, p⟫_ℝ = 0) (Xa : ⟪X, a⟫_ℝ = 0) (Xa2 : ⟪X, a'⟫_ℝ = 0) (aa : ⟪a, a'⟫_ℝ = 0)
    (Yw : ⟪Y, w⟫_ℝ = 0) (Yq : ⟪Y, q⟫_ℝ = 0) (wq : ⟪w, q⟫_ℝ = 0) (Yb : ⟪Y, b⟫_ℝ = 0) (Yb2 : ⟪Y, b'⟫_ℝ = 0) (bb : ⟪b, b'⟫_ℝ = 0)
    (vw : ⟪v, w⟫_ℝ = 0) (aq : ⟪a', q⟫_ℝ = 0) (bp : ⟪b', p⟫_ℝ = 0) (Yv : ⟪Y, v⟫_ℝ ≠ 0) (Xw : ⟪X, w⟫_ℝ ≠ 0) : ⟪a, b⟫_ℝ ≠ 0 := by
  obtain ⟨r1, e1⟩ := cross_eq hX Xv' hp (sy Xp) (sy vp)
  obtain ⟨r2, e2⟩ := cross_eq hY Yw' hq (sy Yq) (sy wq)
  obtain ⟨r3, e3⟩ := cross_eq hX Xq' ha' (sy Xa2) aq
  obtain ⟨r4, e4⟩ := cross_eq hX Xa' ha (sy Xa) aa
  obtain ⟨r5, e5⟩ := cross_eq hY Yp' hb' (sy Yb2) bp
  obtain ⟨r6, e6⟩ := cross_eq hY Yb' hb (sy Yb) bb
  intro o
  have z : ⟪cross X (cross X (cross Y w)), cross Y (cross Y (cross X v))⟫_ℝ = 0 := by
    rw [e2, e1, cross_smul, cross_smul, cross_smul, cross_smul, e3, e5, cross_smul, cross_smul, e4, e6]
    simp only [real_inner_smul_left, real_inner_smul_right, o, mul_zero]
  have d := det_mul Y w X X v Y
  have i := inner_cross Y w X v
  have o1 : ⟪X, cross X v⟫_ℝ = 0 := sy (cross_orth_left X v)
  have o2 : ⟪cross Y w, Y⟫_ℝ = 0 := cross_orth_left Y w
  rw [cross_cross, cross_cross, inner_sub_left, inner_sub_right, inner_sub_right] at z
  simp only [real_inner_smul_left, real_inner_smul_right, o1, o2] at z
  rw [real_inner_comm X (cross Y w), real_inner_comm Y (cross X v)] at d
  rw [sy vw, sy Yw, Xv, real_inner_comm X w, real_inner_comm X Y] at d
  rw [sy vw, real_inner_comm X w, real_inner_comm X Y] at i
  have k : ⟪Y, v⟫_ℝ * ⟪X, w⟫_ℝ * (⟪X, Y⟫_ℝ ^ 2 + ⟪X, X⟫_ℝ * ⟪Y, Y⟫_ℝ) = 0 := by
    linear_combination -z + ⟪X, Y⟫_ℝ * d + ⟪X, X⟫_ℝ * ⟪Y, Y⟫_ℝ * i
  have : 0 < ⟪X, Y⟫_ℝ ^ 2 + ⟪X, X⟫_ℝ * ⟪Y, Y⟫_ℝ := add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (self_pos hX) (self_pos hY))
  exact mul_ne_zero (mul_ne_zero Yv Xw) this.ne' k

end SwitchOffCap
