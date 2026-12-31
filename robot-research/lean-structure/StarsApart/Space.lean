import StarsApart.Statement
import TypeCosts.Costs
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # The two planes, the chain in coordinates, the bisector (proofs) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace StarsApart

theorem sy {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪b, a⟫_ℝ = 0 := by rwa [real_inner_comm]

theorem ne_of_unit {a : E} (h : ‖a‖ = 1) : a ≠ 0 := by rintro rfl; simp at h

/-- Two vectors perpendicular to the same two perpendicular vectors are parallel. -/
theorem par {a b v w : E} (ha : a ≠ 0) (hb : b ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (hv : v ≠ 0) (hw : w ≠ 0) (va : ⟪v, a⟫_ℝ = 0) (vb : ⟪v, b⟫_ℝ = 0)
    (wa : ⟪w, a⟫_ℝ = 0) (wb : ⟪w, b⟫_ℝ = 0) : ∃ r : ℝ, r ≠ 0 ∧ w = r • v := by
  obtain ⟨r, h⟩ := BowTies.third ha hb hv ab (sy va) (sy vb) wa wb
  exact ⟨r, by rintro rfl; exact hw (by rw [h, zero_smul]), h⟩

/-! ### Projections -/

theorem flat_perp {n : E} (hn : n ≠ 0) (v : E) : ⟪flat n v, n⟫_ℝ = 0 := by
  have := (BowTies.inner_self_pos hn).ne'
  rw [flat, inner_sub_left, real_inner_smul_left, real_inner_comm n v]; field_simp; ring

theorem flat_inner {n z : E} (v : E) (h : ⟪n, z⟫_ℝ = 0) : ⟪flat n v, z⟫_ℝ = ⟪v, z⟫_ℝ := by
  rw [flat, inner_sub_left, real_inner_smul_left, h]; ring

theorem alt_even {α : Type*} {X Y : α} {k : ℕ} (h : Even k) : alt X Y k = X := ite_eq_left h
theorem alt_odd {α : Type*} {X Y : α} {k : ℕ} (h : ¬Even k) : alt X Y k = Y := ite_eq_right h

theorem chain_perp {X Y f : E} (hX : X ≠ 0) (hY : Y ≠ 0) : ∀ k, ⟪chain X Y f k, alt X Y k⟫_ℝ = 0
  | 0 => by rw [alt_even (by decide)]; exact flat_perp hX f
  | k + 1 => flat_perp (by unfold alt; split_ifs <;> assumption) _

/-! ### Coordinates -/

section axes
variable {X Y H U W : E}

theorem Axes.symm (A : Axes X Y H U W) : Axes Y X H W U :=
  ⟨A.nH, A.nW, A.nU, A.YH, A.XH, A.YW, A.XU, A.WH, A.UH, by rw [real_inner_comm]; exact A.pos⟩

theorem Axes.neg (A : Axes X Y H U W) : Axes X Y (-H) U W :=
  ⟨by rw [norm_neg]; exact A.nH, A.nU, A.nW, by rw [inner_neg_right, A.XH, neg_zero], by rw [inner_neg_right, A.YH, neg_zero], A.XU, A.YW,
    by rw [inner_neg_right, A.UH, neg_zero], by rw [inner_neg_right, A.WH, neg_zero], A.pos⟩

theorem Axes.frame (A : Axes X Y H U W) (hX : X ≠ 0) : IsFrame (‖X‖⁻¹ • X) U H := by
  have := norm_ne_zero_iff.2 hX
  exact ⟨by rw [norm_smul, norm_inv, norm_norm]; field_simp, A.nU, A.nH, by rw [real_inner_smul_left, A.XU, mul_zero],
    by rw [real_inner_smul_left, A.XH, mul_zero], A.UH⟩

theorem Axes.innerX (A : Axes X Y H U W) (hX : X ≠ 0) {v : E} (h : ⟪v, X⟫_ℝ = 0) (z : E) :
    ⟪v, z⟫_ℝ = ⟪v, U⟫_ℝ * ⟪z, U⟫_ℝ + ⟪v, H⟫_ℝ * ⟪z, H⟫_ℝ := by
  rw [(A.frame hX).inner v z, real_inner_smul_right, h]; ring

theorem Axes.innerY (A : Axes X Y H U W) (hY : Y ≠ 0) {v : E} (h : ⟪v, Y⟫_ℝ = 0) (z : E) :
    ⟪v, z⟫_ℝ = ⟪v, W⟫_ℝ * ⟪z, W⟫_ℝ + ⟪v, H⟫_ℝ * ⟪z, H⟫_ℝ := A.symm.innerX hY h z

/-- In the plane `X⊥` the `W`-coordinate is `p` times the `U`-coordinate. -/
theorem Axes.wX (A : Axes X Y H U W) (hX : X ≠ 0) {v : E} (h : ⟪v, X⟫_ℝ = 0) : ⟪v, W⟫_ℝ = ⟪U, W⟫_ℝ * ⟪v, U⟫_ℝ := by
  rw [A.innerX hX h W, A.WH, real_inner_comm W U]; ring

theorem Axes.uY (A : Axes X Y H U W) (hY : Y ≠ 0) {v : E} (h : ⟪v, Y⟫_ℝ = 0) : ⟪v, U⟫_ℝ = ⟪U, W⟫_ℝ * ⟪v, W⟫_ℝ := by
  rw [A.symm.wX hY h, real_inner_comm U W]

/-- A vector of `X⊥` against a vector of `Y⊥`. -/
theorem Axes.cross (A : Axes X Y H U W) (hX : X ≠ 0) (hY : Y ≠ 0) {v z : E} (h : ⟪v, X⟫_ℝ = 0) (h' : ⟪z, Y⟫_ℝ = 0) :
    ⟪v, z⟫_ℝ = ⟪v, H⟫_ℝ * ⟪z, H⟫_ℝ + ⟪U, W⟫_ℝ * (⟪v, U⟫_ℝ * ⟪z, W⟫_ℝ) := by
  rw [A.innerX hX h z, A.uY hY h']; ring

theorem Axes.zero (A : Axes X Y H U W) (hX : X ≠ 0) {v : E} (h : ⟪v, X⟫_ℝ = 0) (hU : ⟪v, U⟫_ℝ = 0) (hH : ⟪v, H⟫_ℝ = 0) : v = 0 := by
  have := A.innerX hX h v
  rw [hU, hH, zero_mul, add_zero] at this
  exact inner_self_eq_zero.1 this

/-- `U·W = |cos|` of the angle between `X` and `Y`. -/
theorem Axes.cos (A : Axes X Y H U W) (hX : X ≠ 0) (hY : Y ≠ 0) : ⟪U, W⟫_ℝ = |⟪X, Y⟫_ℝ| / (‖X‖ * ‖Y‖) := by
  have hx := norm_pos_iff.2 hX
  have hy := norm_pos_iff.2 hY
  have F := A.frame hX
  have e1 := F.inner Y Y
  have e2 := F.inner W W
  have e3 := F.inner Y W
  rw [real_inner_self_eq_norm_sq, A.YH] at e1
  rw [real_inner_self_eq_norm_sq, A.nW, A.WH, real_inner_comm U W] at e2
  rw [A.YW, A.YH, real_inner_comm U W] at e3
  have e4 : ⟪X, Y⟫_ℝ = ‖X‖ * ⟪Y, ‖X‖⁻¹ • X⟫_ℝ := by rw [real_inner_smul_right, real_inner_comm X Y]; field_simp
  set y1 := ⟪Y, ‖X‖⁻¹ • X⟫_ℝ
  set y2 := ⟪Y, U⟫_ℝ
  set a := ⟪W, ‖X‖⁻¹ • X⟫_ℝ
  have h : (⟪U, W⟫_ℝ * ‖Y‖) ^ 2 = y1 ^ 2 := by
    have : a * y1 = -(⟪U, W⟫_ℝ * y2) := by linarith
    have : (a * y1) ^ 2 = (⟪U, W⟫_ℝ * y2) ^ 2 := by rw [this]; ring
    rw [mul_pow, e1]; linear_combination -y1 ^ 2 * e2 - this
  rw [e4, abs_mul, abs_of_pos hx, mul_div_mul_left _ _ hx.ne', eq_div_iff hy.ne', ← abs_of_nonneg (mul_nonneg A.pos hy.le)]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h

theorem Axes.lt_one (A : Axes X Y H U W) (hX : X ≠ 0) (hY : Y ≠ 0) (h : ∀ r : ℝ, Y ≠ r • X) : ⟪U, W⟫_ℝ < 1 := by
  rw [A.cos hX hY, ← abs_of_pos (mul_pos (norm_pos_iff.2 hX) (norm_pos_iff.2 hY)), ← abs_div]
  refine lt_of_le_of_ne (abs_real_inner_div_norm_mul_norm_le_one X Y) fun e => ?_
  obtain ⟨-, r, -, e⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff X Y).1 e
  exact h r e

theorem exists_axes (hX : X ≠ 0) (hY : Y ≠ 0) (h : ∀ r : ℝ, Y ≠ r • X) : ∃ H U W, Axes X Y H U W := by
  have unit : ∀ {v : E}, v ≠ 0 → ‖(‖v‖⁻¹ • v)‖ = 1 := fun {v} hv => by
    have := norm_ne_zero_iff.2 hv
    rw [norm_smul, norm_inv, norm_norm]; field_simp
  obtain ⟨n, n0, nX, nY⟩ := TypeCosts.exists_normal hX h
  have two : ∀ {Z : E}, Z ≠ 0 → ⟪n, Z⟫_ℝ = 0 → ∃ q : E, ‖q‖ = 1 ∧ ⟪Z, q⟫_ℝ = 0 ∧ ⟪q, ‖n‖⁻¹ • n⟫_ℝ = 0 := by
    intro Z hZ hn
    obtain ⟨q, q0, q1, q2⟩ := TypeCosts.exists_normal (u := Z) (v := n) hZ (by rintro r rfl; exact n0 (by
      have := hn; rw [real_inner_smul_left] at this
      rcases mul_eq_zero.1 this with k | k
      · rw [k, zero_smul]
      · exact absurd (inner_self_eq_zero.1 k) hZ))
    exact ⟨_, unit q0, by rw [real_inner_smul_right, sy q1, mul_zero], by rw [real_inner_smul_left, real_inner_smul_right, q2, mul_zero, mul_zero]⟩
  obtain ⟨U, u1, u2, u3⟩ := two hX nX
  obtain ⟨W, w1, w2, w3⟩ := two hY nY
  have hh : ∀ {Z : E}, ⟪n, Z⟫_ℝ = 0 → ⟪Z, ‖n‖⁻¹ • n⟫_ℝ = 0 := fun k => by rw [real_inner_smul_right, sy k, mul_zero]
  rcases le_total 0 ⟪U, W⟫_ℝ with k | k
  · exact ⟨_, U, W, unit n0, u1, w1, hh nX, hh nY, u2, w2, u3, w3, k⟩
  · exact ⟨_, U, -W, unit n0, u1, by rw [norm_neg]; exact w1, hh nX, hh nY, u2, by rw [inner_neg_right, w2, neg_zero], u3,
      by rw [inner_neg_left, w3, neg_zero], by rw [inner_neg_right]; linarith⟩

/-! ### The chain -/

/-- The coordinates of the `k`-th projection: `c` along `H`, and `p^k s` along `U` or `W`. -/
theorem Axes.chain (A : Axes X Y H U W) (hX : X ≠ 0) (hY : Y ≠ 0) (f : E) : ∀ k,
    ⟪chain X Y f k, H⟫_ℝ = ⟪f, H⟫_ℝ ∧ ⟪chain X Y f k, alt U W k⟫_ℝ = ⟪U, W⟫_ℝ ^ k * ⟪f, U⟫_ℝ
  | 0 => by
    rw [alt_even (by decide)]
    exact ⟨flat_inner f A.XH, by rw [pow_zero, one_mul]; exact flat_inner f A.XU⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := A.chain hX hY f k
    have h3 := chain_perp (f := f) hX hY k
    by_cases e : Even k
    · have e' : ¬Even (k + 1) := by simpa [Nat.even_add_one] using e
      rw [alt_even e] at h2 h3
      rw [alt_odd e']
      have he : StarsApart.chain X Y f (k + 1) = flat Y (StarsApart.chain X Y f k) := by rw [StarsApart.chain, alt_odd e']
      rw [he, flat_inner _ A.YH, flat_inner _ A.YW, h1, A.wX hX h3, h2]
      exact ⟨rfl, by ring⟩
    · have e' : Even (k + 1) := by simpa [Nat.even_add_one] using e
      rw [alt_odd e] at h2 h3
      rw [alt_even e']
      have he : StarsApart.chain X Y f (k + 1) = flat X (StarsApart.chain X Y f k) := by rw [StarsApart.chain, alt_even e']
      rw [he, flat_inner _ A.XH, flat_inner _ A.XU, h1, A.uY hY h3, h2]
      exact ⟨rfl, by ring⟩

/-- The two members of the equation (1): `f · (last projection) = c² + p^(2m-1) s t`. -/
theorem Axes.chain_inner (A : Axes X Y H U W) (hX : X ≠ 0) (hY : Y ≠ 0) (f : E) {k : ℕ} (hk : ¬Even k) :
    ⟪f, StarsApart.chain X Y f k⟫_ℝ = ⟪f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ k * (⟪f, U⟫_ℝ * ⟪f, W⟫_ℝ) := by
  obtain ⟨h1, h2⟩ := A.chain hX hY f k
  have h3 := chain_perp (f := f) hX hY k
  rw [alt_odd hk] at h2 h3
  rw [real_inner_comm, A.innerY hY h3 f, h1, h2]; ring

theorem Axes.chain_ne (A : Axes X Y H U W) (hX : X ≠ 0) (hY : Y ≠ 0) {f : E} (hc : ⟪f, H⟫_ℝ ≠ 0) (k : ℕ) : StarsApart.chain X Y f k ≠ 0 := by
  intro h; have := (A.chain hX hY f k).1; rw [h, inner_zero_left] at this; exact hc this.symm

/-! ### The bisector -/

theorem bisector_norm (hX : X ≠ 0) (hY : Y ≠ 0) : ‖bisector X Y‖ ^ 2 = 2 * (‖X‖ * ‖Y‖) ^ 2 * (1 + |⟪X, Y⟫_ℝ| / (‖X‖ * ‖Y‖)) := by
  have hx := norm_pos_iff.2 hX
  have hy := norm_pos_iff.2 hY
  unfold bisector
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right]
  split_ifs with h
  · rw [abs_of_nonneg h, norm_norm, norm_norm]; field_simp; ring
  · rw [abs_of_neg (not_le.1 h), norm_norm, norm_neg, norm_norm]; field_simp; ring

/-- The substitution of section 3: `s t = b² (|f|² - c²) - (f·E)²` with `b² = (1+p)/2` and `E` the unit vector of the bisector.  It needs `p ≠ 0`. -/
theorem Axes.bisect (A : Axes X Y H U W) (hX : X ≠ 0) (hY : Y ≠ 0) (hp : 0 < ⟪U, W⟫_ℝ) (f : E) :
    ⟪f, U⟫_ℝ * ⟪f, W⟫_ℝ = (1 + ⟪U, W⟫_ℝ) / 2 * (‖f‖ ^ 2 - ⟪f, H⟫_ℝ ^ 2) - ⟪f, bisector X Y⟫_ℝ ^ 2 / ‖bisector X Y‖ ^ 2 := by
  have hx := norm_pos_iff.2 hX
  have hy := norm_pos_iff.2 hY
  have cs := A.cos hX hY
  rw [bisector_norm hX hY, ← cs]
  have F := A.frame hX
  have e1 := F.inner Y Y
  have e2 := F.inner W W
  have e3 := F.inner Y W
  have e5 := F.inner f f
  have e6 := F.inner f W
  have e7 := F.inner f Y
  rw [real_inner_self_eq_norm_sq, A.YH] at e1
  rw [real_inner_self_eq_norm_sq, A.nW, A.WH, real_inner_comm U W] at e2
  rw [A.YW, A.YH, real_inner_comm U W] at e3
  rw [real_inner_self_eq_norm_sq] at e5
  rw [A.WH, real_inner_comm U W] at e6
  rw [A.YH] at e7
  have e4 : ⟪X, Y⟫_ℝ = ‖X‖ * ⟪Y, ‖X‖⁻¹ • X⟫_ℝ := by rw [real_inner_smul_right, real_inner_comm X Y]; field_simp
  have e8 : ⟪f, X⟫_ℝ = ‖X‖ * ⟪f, ‖X‖⁻¹ • X⟫_ℝ := by rw [real_inner_smul_right]; field_simp
  have cs' : |⟪X, Y⟫_ℝ| = ⟪U, W⟫_ℝ * (‖X‖ * ‖Y‖) := by rw [cs]; field_simp
  have key : ∃ e : ℝ, e ^ 2 = 1 ∧ ⟪f, bisector X Y⟫_ℝ = ‖Y‖ * ⟪f, X⟫_ℝ + e * ‖X‖ * ⟪f, Y⟫_ℝ ∧ e * ⟪X, Y⟫_ℝ = |⟪X, Y⟫_ℝ| := by
    unfold bisector
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    split_ifs with h
    · exact ⟨1, by norm_num, by ring, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1, by norm_num, by ring, by rw [abs_of_neg (not_le.1 h)]; ring⟩
  obtain ⟨e, he, k1, k2⟩ := key
  rw [k1, e8, e7]
  rw [cs', e4] at k2
  clear k1 cs' e8 e7 cs
  rw [e6]
  set p := ⟪U, W⟫_ℝ
  set y1 := ⟪Y, ‖X‖⁻¹ • X⟫_ℝ
  set y2 := ⟪Y, U⟫_ℝ
  set a := ⟪W, ‖X‖⁻¹ • X⟫_ℝ
  set f1 := ⟪f, ‖X‖⁻¹ • X⟫_ℝ
  set f2 := ⟪f, U⟫_ℝ
  set f3 := ⟪f, H⟫_ℝ
  have k3 : e * y1 = p * ‖Y‖ := by
    have : ‖X‖ * (e * y1) = ‖X‖ * (p * ‖Y‖) := by linarith
    exact mul_left_cancel₀ hx.ne' this
  have k4 : e * y2 = -a * ‖Y‖ := by
    have : p * (e * y2) = p * (-a * ‖Y‖) := by linear_combination -a * k3 - e * e3
    exact mul_left_cancel₀ hp.ne' this
  have k5 : ‖Y‖ * (‖X‖ * f1) + e * ‖X‖ * (f1 * y1 + f2 * y2 + f3 * 0) = ‖X‖ * ‖Y‖ * ((1 + p) * f1 - a * f2) := by
    linear_combination ‖X‖ * f1 * k3 + ‖X‖ * f2 * k4
  rw [k5, e5]
  have : 1 + p ≠ 0 := by linarith
  field_simp
  have e2' : a ^ 2 = 1 - p ^ 2 := by linarith
  linear_combination f2 ^ 2 * e2'

end axes

end StarsApart
