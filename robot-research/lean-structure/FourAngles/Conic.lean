import FourAngles.Family
import LinearRelations.KRay

/-! # The two conics (057zzr, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares LinearRelations

namespace FourAngles

/-- The quadratic form `x · A x` of the text. -/
noncomputable def con (p q x : E) : ℝ := ⟪p, x⟫_ℝ * ⟪q, x⟫_ℝ - ⟪p, q⟫_ℝ * ⟪x, x⟫_ℝ

/-- Its bilinear form `x · A y`. -/
noncomputable def pol (p q x y : E) : ℝ := (⟪p, x⟫_ℝ * ⟪q, y⟫_ℝ + ⟪p, y⟫_ℝ * ⟪q, x⟫_ℝ) / 2 - ⟪p, q⟫_ℝ * ⟪x, y⟫_ℝ

/-- The dual form: `4 det B` times `x · B⁻¹ x` (`dual_operator`). -/
noncomputable def dual (s t x : E) : ℝ := 4 * ⟪s, t⟫_ℝ * ⟪s, x⟫_ℝ * ⟪t, x⟫_ℝ - (⟪s, s⟫_ℝ * ⟪t, t⟫_ℝ * ⟪x, x⟫_ℝ
  + 2 * ⟪s, t⟫_ℝ * ⟪s, x⟫_ℝ * ⟪t, x⟫_ℝ - ⟪s, s⟫_ℝ * ⟪t, x⟫_ℝ ^ 2 - ⟪t, t⟫_ℝ * ⟪s, x⟫_ℝ ^ 2 - ⟪x, x⟫_ℝ * ⟪s, t⟫_ℝ ^ 2)

/-- The operator `B` of the text (`A` for `p, q`). -/
noncomputable def op (s t y : E) : E := (⟪s, y⟫_ℝ / 2) • t + (⟪t, y⟫_ℝ / 2) • s - ⟪s, t⟫_ℝ • y

theorem inner_op (s t x y : E) : ⟪x, op s t y⟫_ℝ = pol s t x y := by
  simp only [op, pol, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_comm x s, real_inner_comm x t]; ring

/-- `dual (B y) = (s·t)(|s|²|t|² - (s·t)²) (y · B y)`: so `dual x` is `x · B⁻¹ x` times a constant, positive for `s · t > 0`. -/
theorem dual_operator (s t y : E) : dual s t (op s t y) = ⟪s, t⟫_ℝ * (⟪s, s⟫_ℝ * ⟪t, t⟫_ℝ - ⟪s, t⟫_ℝ ^ 2) * con s t y := by
  simp only [dual, op, con, inner_sub_right, inner_add_right, inner_sub_left, inner_add_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm s t, real_inner_comm s y, real_inner_comm t y]
  ring

theorem con_smul (p q x : E) (r : ℝ) : con p q (r • x) = r ^ 2 * con p q x := by
  simp only [con, real_inner_smul_right, real_inner_smul_left]; ring

theorem dual_smul (p q x : E) (r : ℝ) : dual p q (r • x) = r ^ 2 * dual p q x := by
  simp only [dual, real_inner_smul_right, real_inner_smul_left]; ring

theorem con_comb (p q x y : E) (a b : ℝ) : con p q (a • x + b • y) = a ^ 2 * con p q x + 2 * a * b * pol p q x y + b ^ 2 * con p q y := by
  simp only [con, pol, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, real_inner_comm x y]; ring

theorem gram_cr (s t x : E) : ⟪cr s t, x⟫_ℝ ^ 2 = ⟪s, s⟫_ℝ * ⟪t, t⟫_ℝ * ⟪x, x⟫_ℝ + 2 * ⟪s, t⟫_ℝ * ⟪s, x⟫_ℝ * ⟪t, x⟫_ℝ
    - ⟪s, s⟫_ℝ * ⟪t, x⟫_ℝ ^ 2 - ⟪t, t⟫_ℝ * ⟪s, x⟫_ℝ ^ 2 - ⟪x, x⟫_ℝ * ⟪s, t⟫_ℝ ^ 2 := by
  simp only [inner_eq]; simp [cr]; ring

theorem prod_cr (s t a b : E) : ⟪s, cr a b⟫_ℝ * ⟪t, cr a b⟫_ℝ = ⟪s, t⟫_ℝ * (⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪a, b⟫_ℝ ^ 2)
    - ⟪s, a⟫_ℝ * (⟪t, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪t, b⟫_ℝ * ⟪a, b⟫_ℝ) + ⟪s, b⟫_ℝ * (⟪t, a⟫_ℝ * ⟪a, b⟫_ℝ - ⟪t, b⟫_ℝ * ⟪a, a⟫_ℝ) := by
  simp only [inner_eq]; simp [cr]; ring

/-- The restriction of the form to the plane of `a, b` has determinant `dual / 4` at the normal. -/
theorem dual_cr (s t a b : E) : dual s t (cr a b) = 4 * (con s t a * con s t b - pol s t a b ^ 2) := by
  have h1 := gram_cr s t (cr a b)
  rw [inner_cr_cr] at h1
  have h2 := prod_cr s t a b
  simp only [dual, con, pol]
  linear_combination h1 + 4 * ⟪s, t⟫_ℝ * h2

theorem cr_cr (x y : E) : cr y (cr x y) = ⟪y, y⟫_ℝ • x - ⟪x, y⟫_ℝ • y := by
  simp only [inner_eq]; ext i; fin_cases i <;> simp [cr] <;> ring

/-- `cr x y ≠ 0` for different directions. -/
theorem cr_ne {x y : E} (hx : x ≠ 0) (h : Different x y) : cr x y ≠ 0 := fun e => by
  have h1 := cr_cr y x
  have h2 : cr y x = 0 := by
    have : cr y x = -cr x y := by ext i; fin_cases i <;> simp [cr] <;> ring
    rw [this, e, neg_zero]
  have h3 : cr x (0 : E) = 0 := by ext i; fin_cases i <;> simp [cr]
  rw [h2, h3] at h1
  have n : ⟪x, x⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hx
  refine h (⟪y, x⟫_ℝ / ⟪x, x⟫_ℝ) ?_
  rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 h1.symm, smul_smul, inv_mul_cancel₀ n, one_smul]

theorem Different.symm' {x y : E} (hx : x ≠ 0) (h : Different x y) : Different y x := fun r e => by
  have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact hx e
  exact h r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])

theorem sw {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪b, a⟫_ℝ = 0 := by rwa [real_inner_comm]

theorem cr_l (a b : E) : ⟪cr a b, a⟫_ℝ = 0 := sw (inner_cr_left a b)
theorem cr_r (a b : E) : ⟪cr a b, b⟫_ℝ = 0 := sw (inner_cr_right a b)

/-- No line lies on the conic: the form does not vanish on a plane. -/
theorem no_line {s t a b : E} (hc : ⟪s, t⟫_ℝ ≠ 0) (ha : a ≠ 0) (h : Different a b) (h1 : con s t a = 0) (h2 : con s t b = 0)
    (h3 : pol s t a b = 0) : False := by
  have n := inner_cr_cr a b a b
  have p : 0 < ⟪cr a b, cr a b⟫_ℝ := real_inner_self_pos.2 (cr_ne ha h)
  rw [n, real_inner_comm a b] at p
  have c2 := mul_pos (sq_pos_of_ne_zero hc) p
  simp only [con, pol] at h1 h2 h3
  have e1 : ⟪s, a⟫_ℝ * ⟪t, a⟫_ℝ = ⟪s, t⟫_ℝ * ⟪a, a⟫_ℝ := by linarith
  have e2 : ⟪s, b⟫_ℝ * ⟪t, b⟫_ℝ = ⟪s, t⟫_ℝ * ⟪b, b⟫_ℝ := by linarith
  have e3 : ⟪s, a⟫_ℝ * ⟪t, b⟫_ℝ + ⟪s, b⟫_ℝ * ⟪t, a⟫_ℝ = 2 * (⟪s, t⟫_ℝ * ⟪a, b⟫_ℝ) := by linarith
  have e4 : (⟪s, a⟫_ℝ * ⟪t, b⟫_ℝ) * (⟪s, b⟫_ℝ * ⟪t, a⟫_ℝ) = (⟪s, t⟫_ℝ * ⟪a, a⟫_ℝ) * (⟪s, t⟫_ℝ * ⟪b, b⟫_ℝ) := by rw [← e1, ← e2]; ring
  have := sq_nonneg (⟪s, a⟫_ℝ * ⟪t, b⟫_ℝ - ⟪s, b⟫_ℝ * ⟪t, a⟫_ℝ)
  have e5 : (⟪s, a⟫_ℝ * ⟪t, b⟫_ℝ - ⟪s, b⟫_ℝ * ⟪t, a⟫_ℝ) ^ 2 = 4 * (⟪s, t⟫_ℝ * ⟪a, b⟫_ℝ) ^ 2
      - 4 * ((⟪s, t⟫_ℝ * ⟪a, a⟫_ℝ) * (⟪s, t⟫_ℝ * ⟪b, b⟫_ℝ)) := by
    linear_combination (⟪s, a⟫_ℝ * ⟪t, b⟫_ℝ + ⟪s, b⟫_ℝ * ⟪t, a⟫_ℝ + 2 * (⟪s, t⟫_ℝ * ⟪a, b⟫_ℝ)) * e3 - 4 * e4
  rw [e5] at this
  linarith

/-! ### Bases and the conic -/

/-- The first ray of a base with two contacts lies on the conic. -/
theorem con_of_base {p q : E} {f : Fin 3 → E} (h0 : ∀ i, f i ≠ 0) (h : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) (hp : ⟪p, f 1⟫_ℝ = 0)
    (hq : ⟪q, f 2⟫_ℝ = 0) : con p q (f 0) = 0 := by
  have e := split (base_frame h0 h) (perp_nz hp) (perp_nz hq)
  have n : ‖f 0‖ ≠ 0 := norm_ne_zero_iff.2 (h0 0)
  rw [nz, real_inner_smul_right, real_inner_smul_right] at e
  rw [con, e, real_inner_self_eq_norm_sq]
  field_simp; ring

/-- Every direction on the conic is the first ray of a base with the two contacts. -/
theorem base_of_con {p q x : E} (p0 : p ≠ 0) (q0 : q ≠ 0) (h : Different p q) (x0 : x ≠ 0) (hx : con p q x = 0) :
    ∃ u v : E, u ≠ 0 ∧ v ≠ 0 ∧ ⟪x, u⟫_ℝ = 0 ∧ ⟪x, v⟫_ℝ = 0 ∧ ⟪u, v⟫_ℝ = 0 ∧ ⟪p, u⟫_ℝ = 0 ∧ ⟪q, v⟫_ℝ = 0 := by
  have par : ∀ {w d : E}, w ≠ 0 → ¬Different x w → ⟪x, d⟫_ℝ = 0 → ⟪w, d⟫_ℝ = 0 := fun {w d} w0 hw hd => by
    unfold Different at hw; push Not at hw
    obtain ⟨r, rfl⟩ := hw
    rw [real_inner_smul_left, hd, mul_zero]
  have third : ∀ {d : E}, d ≠ 0 → ⟪x, d⟫_ℝ = 0 → cr x d ≠ 0 := fun d0 hd => cr_ne x0 fun r e => by
    rw [e, real_inner_smul_right] at hd
    rcases mul_eq_zero.1 hd with r0 | h
    · rw [r0, zero_smul] at e; exact d0 e
    · exact x0 (inner_self_eq_zero.1 h)
  by_cases hp : Different x p <;> by_cases hq : Different x q
  · refine ⟨cr x p, cr x q, cr_ne x0 hp, cr_ne x0 hq, inner_cr_left _ _, inner_cr_left _ _, ?_, inner_cr_right _ _, inner_cr_right _ _⟩
    rw [inner_cr_cr]; rw [con] at hx
    rw [real_inner_comm q x]; linarith
  · refine ⟨cr x p, cr x (cr x p), cr_ne x0 hp, third (cr_ne x0 hp) (inner_cr_left _ _), inner_cr_left _ _, inner_cr_left _ _,
      inner_cr_right _ _, inner_cr_right _ _, par q0 hq (inner_cr_left _ _)⟩
  · refine ⟨cr x (cr x q), cr x q, third (cr_ne x0 hq) (inner_cr_left _ _), cr_ne x0 hq, inner_cr_left _ _, inner_cr_left _ _,
      cr_r _ _, par p0 hp (inner_cr_left _ _), inner_cr_right _ _⟩
  · exfalso
    unfold Different at hp hq; push Not at hp hq
    obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq
    have a0 : a ≠ 0 := by rintro rfl; simp at p0
    exact h (b * a⁻¹) (by rw [smul_smul, mul_assoc, inv_mul_cancel₀ a0, mul_one])

/-- **When the second conic meets the plane of `x`.** -/
theorem dual_nonpos {s t x y : E} (y0 : y ≠ 0) (xy : ⟪x, y⟫_ℝ = 0) (hy : con s t y = 0) : dual s t x ≤ 0 := by
  have h := dual_cr s t y (cr x y)
  rw [cr_cr, xy, zero_smul, sub_zero, dual_smul, hy, zero_mul, zero_sub] at h
  have : 0 < ⟪y, y⟫_ℝ ^ 2 := by have : 0 < ⟪y, y⟫_ℝ := real_inner_self_pos.2 y0; positivity
  by_contra hn
  have := mul_pos this (not_le.1 hn)
  nlinarith [sq_nonneg (pol s t y (cr x y))]

theorem exists_second {s t x : E} (x0 : x ≠ 0) (h : dual s t x ≤ 0) : ∃ y : E, y ≠ 0 ∧ ⟪x, y⟫_ℝ = 0 ∧ con s t y = 0 := by
  obtain ⟨e, e0, he⟩ := exists_perp x
  have k := dual_cr s t e (cr x e)
  rw [cr_cr, he, zero_smul, sub_zero, dual_smul] at k
  obtain ⟨a, b, hab, z⟩ := exists_zero (A := con s t e) (B := 2 * pol s t e (cr x e)) (C := con s t (cr x e)) (by
    have := mul_nonneg (sq_nonneg ⟪e, e⟫_ℝ) (neg_nonneg.2 h); nlinarith)
  refine ⟨a • e + b • cr x e, fun h0 => ?_, ?_, by rw [con_comb]; linarith⟩
  · have h1 := congrArg (fun v => ⟪e, v⟫_ℝ) h0
    have h2 := congrArg (fun v => ⟪cr x e, v⟫_ℝ) h0
    simp only [inner_add_right, real_inner_smul_right, inner_cr_right, cr_r, inner_zero_right, mul_zero, add_zero, zero_add] at h1 h2
    have n1 : ⟪e, e⟫_ℝ ≠ 0 := inner_self_ne_zero.2 e0
    have n2 : ⟪cr x e, cr x e⟫_ℝ ≠ 0 := by
      rw [inner_cr_cr, he, zero_mul, sub_zero]; exact mul_ne_zero (inner_self_ne_zero.2 x0) n1
    exact hab.elim (fun h => h ((mul_eq_zero.1 h1).resolve_right n1)) fun h => h ((mul_eq_zero.1 h2).resolve_right n2)
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, he, inner_cr_left]; ring

/-- At equality the second conic touches the plane of `x`: only one direction `y`. -/
theorem second_unique {s t x y y' : E} (hc : ⟪s, t⟫_ℝ ≠ 0) (x0 : x ≠ 0) (h : dual s t x = 0) (y0 : y ≠ 0) (xy : ⟪x, y⟫_ℝ = 0)
    (xy' : ⟪x, y'⟫_ℝ = 0) (hy : con s t y = 0) (hy' : con s t y' = 0) : ∃ r : ℝ, y' = r • y := by
  have k := dual_cr s t y (cr x y)
  rw [cr_cr, xy, zero_smul, sub_zero, dual_smul, h, hy, zero_mul, zero_sub, mul_zero] at k
  have k : pol s t y (cr x y) = 0 := by
    have : pol s t y (cr x y) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have d : Different y (cr x y) := fun r e => by
    have h1 := inner_cr_right x y
    rw [e, real_inner_smul_right] at h1
    have r0 := (mul_eq_zero.1 h1).resolve_right (inner_self_ne_zero.2 y0)
    have h2 := inner_cr_cr x y x y
    rw [e, r0, zero_smul, inner_zero_left, xy, zero_mul, sub_zero] at h2
    exact mul_ne_zero (inner_self_ne_zero.2 x0) (inner_self_ne_zero.2 y0) h2.symm
  obtain ⟨a, b, rfl⟩ := span_plane x0 xy (inner_cr_left x y) (p := y') (fun a b h => by
    have b0 : b = 0 := by
      by_contra b0
      refine d (-(b⁻¹ * a)) ?_
      have := congrArg (fun v => b⁻¹ • v) h
      simp only [smul_add, smul_smul, inv_mul_cancel₀ b0, one_smul, smul_zero] at this
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
    rw [b0, zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right y0, b0⟩) xy'
  rw [con_comb, hy, k] at hy'
  have hy' : b ^ 2 * con s t (cr x y) = 0 := by linarith
  rcases mul_eq_zero.1 hy' with hb | hb
  · exact ⟨a, by rw [pow_eq_zero_iff two_ne_zero |>.1 hb, zero_smul, add_zero]⟩
  · exact (no_line hc y0 d hy hb k).elim

/-! ### The parametrisation -/

/-- `X(T) = c k² T² p + T n + q`, with `n = k (p × q)`, `c = p · q`. -/
noncomputable def par (p q : E) (k T : ℝ) : E := (⟪p, q⟫_ℝ * k ^ 2 * T ^ 2) • p + T • (k • cr p q) + q

section
variable {p q : E} {k : ℝ}

theorem gram_pos (p0 : p ≠ 0) (h : Different p q) : 0 < ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2 := by
  have : 0 < ⟪cr p q, cr p q⟫_ℝ := real_inner_self_pos.2 (cr_ne p0 h)
  rw [inner_cr_cr, real_inner_comm p q] at this; linarith

theorem crn (p q : E) : ⟪cr p q, cr p q⟫_ℝ = ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2 := by
  rw [inner_cr_cr, real_inner_comm p q]; ring

/-- The number `⟪X, m⟫` with `m = |p|² q - (p·q) p`, orthogonal to `p` and to `n`. -/
theorem par_m (T : ℝ) : ⟪p, p⟫_ℝ * ⟪q, par p q k T⟫_ℝ - ⟪p, q⟫_ℝ * ⟪p, par p q k T⟫_ℝ = ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2 := by
  simp only [par, inner_add_right, real_inner_smul_right, inner_cr_left, inner_cr_right, real_inner_comm p q]; ring

theorem par_n (T : ℝ) : ⟪cr p q, par p q k T⟫_ℝ = T * k * (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2) := by
  simp only [par, inner_add_right, real_inner_smul_right, cr_l, cr_r, crn]; ring

theorem par_con (T : ℝ) : con p q (par p q k T) = 0 := by
  simp only [con, par, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, inner_cr_left, inner_cr_right, cr_l,
    cr_r, crn, real_inner_comm p q]
  ring

theorem par_ne (p0 : p ≠ 0) (h : Different p q) (T : ℝ) : par p q k T ≠ 0 := fun e => by
  have := par_m (p := p) (q := q) (k := k) T
  rw [e, inner_zero_right, inner_zero_right] at this
  linarith [gram_pos p0 h]

/-- Different parameters give different directions. -/
theorem par_inj (p0 : p ≠ 0) (h : Different p q) (k0 : k ≠ 0) {T T' r : ℝ} (e : par p q k T' = r • par p q k T) : T' = T := by
  have g := gram_pos p0 h
  have h1 := par_m (p := p) (q := q) (k := k) T'
  have h2 := par_n (p := p) (q := q) (k := k) T'
  have h3 := par_m (p := p) (q := q) (k := k) T
  have h4 := par_n (p := p) (q := q) (k := k) T
  rw [e, real_inner_smul_right, real_inner_smul_right] at h1
  rw [e, real_inner_smul_right, h4] at h2
  have r1 : r = 1 := by
    refine mul_right_cancel₀ g.ne' ?_; linear_combination h1 - r * h3
  rw [r1, one_mul] at h2
  exact (mul_right_cancel₀ k0 (mul_right_cancel₀ g.ne' h2)).symm

/-- Every point of the conic except `p` has a parameter. -/
theorem par_surj (hc : ⟪p, q⟫_ℝ ≠ 0) (p0 : p ≠ 0) (h : Different p q) (k0 : k ≠ 0) {x : E} (x0 : x ≠ 0) (hx : con p q x = 0)
    (px : Different p x) : ∃ T r : ℝ, r ≠ 0 ∧ x = r • par p q k T := by
  have g := gram_pos p0 h
  have n0 := cr_ne p0 h
  have nn : ⟪cr p q, cr p q⟫_ℝ ≠ 0 := inner_self_ne_zero.2 n0
  set b := ⟪cr p q, x⟫_ℝ / ⟪cr p q, cr p q⟫_ℝ with hb
  obtain ⟨a, d, e⟩ := span_plane (n := cr p q) (e := p) (f := q) (p := x - b • cr p q) n0 (cr_l _ _) (cr_r _ _) (fun a d e => by
      have d0 : d = 0 := by
        by_contra d0
        refine h (-(d⁻¹ * a)) ?_
        have := congrArg (fun v => d⁻¹ • v) e
        simp only [smul_add, smul_smul, inv_mul_cancel₀ d0, one_smul, smul_zero] at this
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
      rw [d0, zero_smul, add_zero] at e
      exact ⟨(smul_eq_zero.1 e).resolve_right p0, d0⟩)
    (by rw [inner_sub_right, real_inner_smul_right, hb, div_mul_cancel₀ _ nn, sub_self])
  have ex : x = a • p + d • q + b • cr p q := by rw [← e]; module
  clear_value b
  have F : (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2) * (a * d - ⟪p, q⟫_ℝ * b ^ 2) = 0 := by
    rw [← hx, ex]
    simp only [con, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, inner_cr_left, inner_cr_right, cr_l,
      cr_r, crn, real_inner_comm p q]
    ring
  have F := (mul_eq_zero.1 F).resolve_left g.ne'
  have d0 : d ≠ 0 := by
    rintro rfl
    have : b = 0 := by
      have : ⟪p, q⟫_ℝ * b ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hc)
    exact px a (by rw [ex, this]; simp)
  have ha : a = ⟪p, q⟫_ℝ * b ^ 2 / d := by field_simp; linarith
  refine ⟨b / (d * k), d, d0, ?_⟩
  rw [ex, par, ha]
  simp only [smul_add, smul_smul]
  have e1 : d * (⟪p, q⟫_ℝ * k ^ 2 * (b / (d * k)) ^ 2) = ⟪p, q⟫_ℝ * b ^ 2 / d := by field_simp
  have e2 : d * (b / (d * k) * k) = b := by field_simp
  rw [e1, ← mul_assoc, mul_assoc d, e2]; abel

end

end FourAngles
