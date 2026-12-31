import TwoBaseMatrix.Param
import TwoBaseMatrix.Minors
import FourAngles.Quartic

/-! # The matrix test (057zzz) -/

open scoped InnerProductSpace Matrix
open TriangleRules ThreeSquares FourAngles ForcedProjections LinearRelations

namespace TwoBaseMatrix

variable {p q s t n m : E} {L M : ℝ}

theorem vol_eq (a b c : E) : vol a b c = ⟪cr a b, c⟫_ℝ := by
  rw [vol, Matrix.det_fin_three, inner_eq]; simp [cr]; ring

theorem vol_eq' (a b c : E) : vol a b c = ⟪a, cr b c⟫_ℝ := by
  rw [vol, Matrix.det_fin_three, inner_eq]; simp [cr]; ring

theorem Oriented.ne (O : Oriented p q s t) : p ≠ 0 ∧ q ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 :=
  have h1 := st_ne O.pos.1.ne'
  have h2 := st_ne O.pos.2.1.ne'
  ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem fits_unit (h : 0 < ⟪p, q⟫_ℝ) (d : Different p q) : Fits' 1 1 (√⟪p, q⟫_ℝ)⁻¹ p q (cr p q) := by
  have p0 := (st_ne h.ne').1
  refine ⟨p0, d, cr_ne p0 d, cr_l p q, cr_r p q, one_ne_zero, one_ne_zero, inv_ne_zero (Real.sqrt_pos.2 h).ne', ?_⟩
  rw [inv_pow, Real.sq_sqrt h.le, crn, gram]; field_simp

/-- **Section 1, the parametrization**: up to sign, the possible `x` are `a² p + b² q + ab (p × q)/√(p·q)`. -/
theorem parametrization (h : 0 < ⟪p, q⟫_ℝ) (d : Different p q) (x : E) : (∃ f : Fin 3 → E, (∀ i, f i ≠ 0) ∧ (∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) ∧
    ⟪p, f 1⟫_ℝ = 0 ∧ ⟪q, f 2⟫_ℝ = 0 ∧ f 0 = x) ↔ ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (x = a ^ 2 • p + b ^ 2 • q + (a * b / √⟪p, q⟫_ℝ) • cr p q ∨ x = -(a ^ 2 • p + b ^ 2 • q + (a * b / √⟪p, q⟫_ℝ) • cr p q)) := by
  have F := fits_unit h d
  have e : ∀ a b : ℝ, vec 1 1 (√⟪p, q⟫_ℝ)⁻¹ p q (cr p q) a b = a ^ 2 • p + b ^ 2 • q + (a * b / √⟪p, q⟫_ℝ) • cr p q := fun a b => by
    rw [vec, one_mul, one_mul, inv_mul_eq_div]
  simp only [← e]
  rw [← param_iff F]
  constructor
  · rintro ⟨f, h0, h1, h2, h3, rfl⟩; exact ⟨h0 0, con_of_base h0 h1 h2 h3⟩
  · rintro ⟨x0, hx⟩
    obtain ⟨u, v, u0, v0, h1, h2, h3, h4, h5⟩ := base_of_con F.p0 (st_ne h.ne').2 d x0 hx
    exact ⟨![x, u, v], all_fin (P := fun a => a ≠ 0) x0 u0 v0, orth_fin h1 h2 h3, h4, h5, rfl⟩

/-- The four positive scalings. -/
noncomputable def wt (p q s t : E) : Fin 4 → ℝ := ![√⟪p, s⟫_ℝ, √⟪p, t⟫_ℝ, √⟪q, s⟫_ℝ, √⟪q, t⟫_ℝ]

/-- **`x · y = hᵀ H h`** in the coordinates `h = (ac √(p·s), ad √(p·t), bc √(q·s), bd √(q·t))`. -/
theorem form_H (O : Oriented p q s t) (hB : Balanced p q s t L M) (v : Fin 4 → ℝ) :
    form (gen 1 1 (√⟪p, q⟫_ℝ)⁻¹ 1 1 (√⟪s, t⟫_ℝ)⁻¹ p q (cr p q) s t (cr s t) (root p s q t * L)) v = form (H p q s t L M) (fun i => wt p q s t i * v i) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := O.pos
  have X0 := root_pos a1 a2
  have hY := (root_pos a3 a6).2
  have hZ := (root_pos a4 a5).2
  have c1 := Real.sq_sqrt a1.le; have c2 := Real.sq_sqrt a2.le; have c3 := Real.sq_sqrt a3.le; have c4 := Real.sq_sqrt a4.le
  have c5 := Real.sq_sqrt a5.le; have c6 := Real.sq_sqrt a6.le
  have d1 := Real.sqrt_pos.2 a1; have d2 := Real.sqrt_pos.2 a2; have d3 := Real.sqrt_pos.2 a3; have d4 := Real.sqrt_pos.2 a4
  have d5 := Real.sqrt_pos.2 a5; have d6 := Real.sqrt_pos.2 a6
  have eX : root p q s t = √⟪p, q⟫_ℝ * √⟪s, t⟫_ℝ := Real.sqrt_mul a1.le _
  have eY : root p s q t = √⟪p, s⟫_ℝ * √⟪q, t⟫_ℝ := Real.sqrt_mul a3.le _
  have eZ : root p t q s = √⟪p, t⟫_ℝ * √⟪q, s⟫_ℝ := Real.sqrt_mul a4.le _
  have r1 : r p s t = ⟪p, cr s t⟫_ℝ / (2 * (√⟪p, s⟫_ℝ * √⟪p, t⟫_ℝ * √⟪s, t⟫_ℝ)) := by
    rw [r, vol_eq', Real.sqrt_mul (mul_pos a3 a4).le, Real.sqrt_mul a3.le]
  have r2 : r p q s = ⟪cr p q, s⟫_ℝ / (2 * (√⟪p, q⟫_ℝ * √⟪p, s⟫_ℝ * √⟪q, s⟫_ℝ)) := by
    rw [r, vol_eq, Real.sqrt_mul (mul_pos a1 a3).le, Real.sqrt_mul a1.le]
  have r3 : r p q t = ⟪cr p q, t⟫_ℝ / (2 * (√⟪p, q⟫_ℝ * √⟪p, t⟫_ℝ * √⟪q, t⟫_ℝ)) := by
    rw [r, vol_eq, Real.sqrt_mul (mul_pos a1 a4).le, Real.sqrt_mul a1.le]
  have r4 : r q s t = ⟪q, cr s t⟫_ℝ / (2 * (√⟪q, s⟫_ℝ * √⟪q, t⟫_ℝ * √⟪s, t⟫_ℝ)) := by
    rw [r, vol_eq', Real.sqrt_mul (mul_pos a5 a6).le, Real.sqrt_mul a5.le]
  -- the free entries
  have f1 : (√⟪p, q⟫_ℝ)⁻¹ * (√⟪s, t⟫_ℝ)⁻¹ * ⟪cr p q, cr s t⟫_ℝ / 2 - root p s q t * L = root p t q s * M := by
    have : (√⟪p, q⟫_ℝ)⁻¹ * (√⟪s, t⟫_ℝ)⁻¹ * ⟪cr p q, cr s t⟫_ℝ / 2 = (root p s q t ^ 2 - root p t q s ^ 2) / (2 * root p q s t) := by
      rw [inner_cr_cr, hY, hZ, eX]; field_simp
    rw [this, ← hB]; ring
  have e1 : √⟪p, s⟫_ℝ * √⟪p, t⟫_ℝ * r p s t = (√⟪s, t⟫_ℝ)⁻¹ * ⟪p, cr s t⟫_ℝ / 2 := by rw [r1]; field_simp
  have e2 : √⟪p, s⟫_ℝ * √⟪q, s⟫_ℝ * r p q s = (√⟪p, q⟫_ℝ)⁻¹ * ⟪cr p q, s⟫_ℝ / 2 := by rw [r2]; field_simp
  have e3 : √⟪p, t⟫_ℝ * √⟪q, t⟫_ℝ * r p q t = (√⟪p, q⟫_ℝ)⁻¹ * ⟪cr p q, t⟫_ℝ / 2 := by rw [r3]; field_simp
  have e4 : √⟪q, s⟫_ℝ * √⟪q, t⟫_ℝ * r q s t = (√⟪s, t⟫_ℝ)⁻¹ * ⟪q, cr s t⟫_ℝ / 2 := by rw [r4]; field_simp
  simp only [gen, one_mul, mul_one, f1]
  simp [form, H, wt, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  rw [eY, eZ]
  linear_combination -(v 0 ^ 2 * c3) - v 1 ^ 2 * c4 - v 2 ^ 2 * c5 - v 3 ^ 2 * c6 - 2 * v 0 * v 1 * e1 - 2 * v 0 * v 2 * e2 - 2 * v 1 * v 3 * e3
    - 2 * v 2 * v 3 * e4

theorem H_symm : (H p q s t L M).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem H_iff (O : Oriented p q s t) (hB : Balanced p q s t L M) : (H p q s t L M).PosDef ↔
    (gen 1 1 (√⟪p, q⟫_ℝ)⁻¹ 1 1 (√⟪s, t⟫_ℝ)⁻¹ p q (cr p q) s t (cr s t) (root p s q t * L)).PosDef := by
  obtain ⟨-, -, a3, a4, a5, a6⟩ := O.pos
  have w0 : ∀ i, wt p q s t i ≠ 0 := fun i => by
    fin_cases i; exacts [(Real.sqrt_pos.2 a3).ne', (Real.sqrt_pos.2 a4).ne', (Real.sqrt_pos.2 a5).ne', (Real.sqrt_pos.2 a6).ne']
  rw [posDef_iff H_symm, posDef_iff (gen_symm _)]
  constructor
  · intro h v hv
    rw [form_H O hB]
    exact h _ fun e => hv (funext fun i => (mul_eq_zero.1 (congrFun e i)).resolve_left (w0 i))
  · intro h v hv
    have := h (fun i => (wt p q s t i)⁻¹ * v i) fun e => hv (funext fun i => (mul_eq_zero.1 (congrFun e i)).resolve_left (inv_ne_zero (w0 i)))
    rw [form_H O hB] at this
    simpa only [mul_inv_cancel_left₀ (w0 _)] using this

/-- **The theorem**: the contact problem is impossible exactly when some real `L, M` with (1) make the matrix positive definite. -/
theorem matrix_test (O : Oriented p q s t) : ¬Blocks p q s t ↔ ∃ L M : ℝ, Balanced p q s t L M ∧ (H p q s t L M).PosDef := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := O.pos
  have y := (root_pos a3 a6).1
  have z := (root_pos a4 a5).1
  rw [gen_iff_pos (fits_unit a1 O.pq) (fits_unit a2 O.st) O.ne.2.1 O.ne.2.2.2 (by rw [one_mul, one_mul]; exact a3)]
  constructor
  · rintro ⟨k, hk⟩
    have b : Balanced p q s t (k / root p s q t) (((root p s q t ^ 2 - root p t q s ^ 2) / (2 * root p q s t) - k) / root p t q s) := by
      rw [Balanced, mul_div_cancel₀ _ y.ne', mul_div_cancel₀ _ z.ne']; ring
    exact ⟨_, _, b, (H_iff O b).2 (by rwa [mul_div_cancel₀ _ y.ne'])⟩
  · rintro ⟨L, M, b, h⟩
    exact ⟨_, (H_iff O b).1 h⟩

/-! ### Scalar criteria -/

/-- The number `Dₑ` of section 3. -/
noncomputable def D (p q s t : E) (e : ℝ) : ℝ := r p s t + r q s t - e * (r p q s + r p q t)

/-- What positive definiteness gives on the vectors `(1,0,0,-e)` and `(0,1,-e,0)`. -/
theorem test_vectors (h : (H p q s t L M).PosDef) {e : ℝ} (he : e = 1 ∨ e = -1) :
    0 < 1 - e * L ∧ 0 < 1 - e * M ∧ D p q s t e ^ 2 < 4 * ((1 - e * L) * (1 - e * M)) := by
  have e2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have P := (posDef_iff H_symm).1 h
  have key : ∀ a b : ℝ, form (H p q s t L M) ![a, b, -e * b, -e * a] =
      2 * (1 - e * L) * a ^ 2 + 2 * D p q s t e * a * b + 2 * (1 - e * M) * b ^ 2 := fun a b => by
    simp [form, H, D, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    linear_combination (a ^ 2 + b ^ 2 + 2 * a * b * r q s t) * e2
  have pos : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → 0 < 2 * (1 - e * L) * a ^ 2 + 2 * D p q s t e * a * b + 2 * (1 - e * M) * b ^ 2 := fun a b hab => by
    rw [← key]
    exact P _ fun h0 => hab.elim (fun ha => ha (congrFun h0 0)) fun hb => hb (congrFun h0 1)
  refine ⟨by linarith [pos 1 0 (Or.inl one_ne_zero)], by linarith [pos 0 1 (Or.inr one_ne_zero)], ?_⟩
  by_contra hn
  obtain ⟨a, b, hab, h0⟩ := exists_zero (A := 2 * (1 - e * L)) (B := 2 * D p q s t e) (C := 2 * (1 - e * M)) (by nlinarith)
  exact (pos a b hab).ne' h0

/-- **Section 3, the stronger scalar inequality** (3) suffices for a placement; `e = ±1`. -/
theorem scalar_suffices (O : Oriented p q s t) {e : ℝ} (he : e = 1 ∨ e = -1)
    (h : root p s q t + root p t q s ≤ e * ((root p s q t ^ 2 - root p t q s ^ 2) / (2 * root p q s t)) + √(root p s q t * root p t q s) * |D p q s t e|) :
    Blocks p q s t := by
  by_contra hn
  obtain ⟨L, M, b, P⟩ := (matrix_test O).1 hn
  obtain ⟨h1, h2, h3⟩ := test_vectors P he
  obtain ⟨-, -, a3, a4, a5, a6⟩ := O.pos
  have y := (root_pos a3 a6).1
  have z := (root_pos a4 a5).1
  rw [Balanced] at b
  rw [← b] at h
  generalize root p s q t = Y at *
  generalize root p t q s = Z at *
  have h4 : √(Y * Z) * |D p q s t e| < Y * (1 - e * L) + Z * (1 - e * M) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (mul_pos y z).le, sq_abs]
    have := mul_lt_mul_of_pos_left h3 (mul_pos y z)
    nlinarith [sq_nonneg (Y * (1 - e * L) - Z * (1 - e * M))]
  linarith

/-- **`|Y - Z| ≥ 2X` suffices** for any four such rays, coplanar or not. -/
theorem suffices_for_all (O : Oriented p q s t) (h : 2 * root p q s t ≤ |root p s q t - root p t q s|) : Blocks p q s t := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := O.pos
  have x := (root_pos a1 a2).1
  have y := (root_pos a3 a6).1
  have z := (root_pos a4 a5).1
  have key : ∀ e : ℝ, (e = 1 ∨ e = -1) → 2 * root p q s t ≤ e * (root p s q t - root p t q s) → Blocks p q s t := fun e he h => by
    refine scalar_suffices O he ?_
    have h1 : root p s q t + root p t q s ≤ e * ((root p s q t ^ 2 - root p t q s ^ 2) / (2 * root p q s t)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h (add_pos y z).le
      linarith
    have : 0 ≤ √(root p s q t * root p t q s) * |D p q s t e| := by positivity
    linarith
  rcases abs_cases (root p s q t - root p t q s) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
  · exact key 1 (Or.inl rfl) (by linarith)
  · exact key (-1) (Or.inr rfl) (by linarith)

/-! ### Section 4: over a field -/

theorem fits_field (h : ⟪p, q⟫_ℝ ≠ 0) (d : Different p q) (n0 : n ≠ 0) (np : ⟪n, p⟫_ℝ = 0) (nq : ⟪n, q⟫_ℝ = 0) :
    Fits' (⟪p, q⟫_ℝ * ⟪n, n⟫_ℝ) (gram p q) (gram p q) p q n :=
  have p0 := (st_ne h).1
  have W := (gram_pos' p0 d).ne'
  ⟨p0, d, n0, np, nq, mul_ne_zero h (inner_self_ne_zero.2 n0), W, W, by ring⟩

theorem ray_eq (a b : ℝ) : ray p q n a b = vec (⟪p, q⟫_ℝ * ⟪n, n⟫_ℝ) (gram p q) (gram p q) p q n a b := rfl

/-- The parametrization of section 4, for any `p · q ≠ 0`. -/
theorem ray_iff (h : ⟪p, q⟫_ℝ ≠ 0) (d : Different p q) (n0 : n ≠ 0) (np : ⟪n, p⟫_ℝ = 0) (nq : ⟪n, q⟫_ℝ = 0) (x : E) :
    (x ≠ 0 ∧ con p q x = 0) ↔ ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (x = ray p q n a b ∨ x = -ray p q n a b) :=
  param_iff (fits_field h d n0 np nq) x

/-- `x · y` is the value of the matrix of section 4 at `(ac, ad, bc, bd)`. -/
theorem inner_ray (k a b c d : ℝ) : ⟪ray p q n a b, ray s t m c d⟫_ℝ = form (fieldMatrix p q n s t m k) ![a * c, a * d, b * c, b * d] :=
  inner_vec k a b c d

/-- **Every symmetric matrix that represents `x · y`** is one of ours: only the division of the `abcd` term is free. -/
theorem only_freedom {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm)
    (h : ∀ a b c d : ℝ, ⟪ray p q n a b, ray s t m c d⟫_ℝ = form A ![a * c, a * d, b * c, b * d]) : A = fieldMatrix p q n s t m (A 0 3) := by
  have s' : ∀ i j, A i j = A j i := fun i j => hA.apply j i
  have e : ∀ a b c d : ℝ, form A ![a * c, a * d, b * c, b * d] = form (fieldMatrix p q n s t m (A 0 3)) ![a * c, a * d, b * c, b * d] :=
    fun a b c d => by rw [← h, inner_ray]
  have f : ∀ (B : Matrix (Fin 4) (Fin 4) ℝ), B.IsSymm → ∀ a b c d : ℝ, form B ![a * c, a * d, b * c, b * d] = B 0 0 * (a * c) ^ 2 + B 1 1 * (a * d) ^ 2
      + B 2 2 * (b * c) ^ 2 + B 3 3 * (b * d) ^ 2 + 2 * B 0 1 * (a * c) * (a * d) + 2 * B 0 2 * (a * c) * (b * c)
      + 2 * (B 0 3 + B 1 2) * (a * b * c * d) + 2 * B 1 3 * (a * d) * (b * d) + 2 * B 2 3 * (b * c) * (b * d) := fun B hB a b c d => by
    have s' : ∀ i j, B i j = B j i := fun i j => hB.apply j i
    simp [form, dotProduct, Matrix.mulVec, Fin.sum_univ_four, s' 1 0, s' 2 0, s' 3 0, s' 2 1, s' 3 1, s' 3 2]; ring
  have hF : (fieldMatrix p q n s t m (A 0 3)).IsSymm := gen_symm _
  have t' : ∀ i j, fieldMatrix p q n s t m (A 0 3) i j = fieldMatrix p q n s t m (A 0 3) j i := fun i j => hF.apply j i
  have e3 : fieldMatrix p q n s t m (A 0 3) 0 3 = A 0 3 := rfl
  simp only [f A hA, f _ hF] at e
  have g1 := e 1 0 1 0; have g2 := e 1 0 0 1; have g3 := e 0 1 1 0; have g4 := e 0 1 0 1
  have g5 := e 1 0 1 1; have g6 := e 1 1 1 0; have g7 := e 1 1 0 1; have g8 := e 0 1 1 1; have g9 := e 1 1 1 1
  rw [e3] at g9
  norm_num at g1 g2 g3 g4 g5 g6 g7 g8 g9
  have k5 : A 0 1 = fieldMatrix p q n s t m (A 0 3) 0 1 := by linarith
  have k6 : A 0 2 = fieldMatrix p q n s t m (A 0 3) 0 2 := by linarith
  have k7 : A 1 3 = fieldMatrix p q n s t m (A 0 3) 1 3 := by linarith
  have k8 : A 2 3 = fieldMatrix p q n s t m (A 0 3) 2 3 := by linarith
  have k9 : A 1 2 = fieldMatrix p q n s t m (A 0 3) 1 2 := by linarith
  ext i j
  fin_cases i <;> fin_cases j
  exacts [g1, k5, k6, rfl, by rw [s', t']; exact k5, g2, k9, k7, by rw [s', t']; exact k6, by rw [s', t']; exact k9, g3, k8,
    by rw [s', t']; exact e3.symm, by rw [s', t']; exact k7, by rw [s', t']; exact k8, g4]

/-- **Any representatives, any signs**: impossible exactly if for some rational number the matrix is definite, positive or negative.
Only `p · q ≠ 0`, `s · t ≠ 0`, `p, q` different and `s, t` different are needed. -/
theorem definite_test (h1 : ⟪p, q⟫_ℝ ≠ 0) (h2 : ⟪s, t⟫_ℝ ≠ 0) (d1 : Different p q) (d2 : Different s t) (n0 : n ≠ 0) (np : ⟪n, p⟫_ℝ = 0)
    (nq : ⟪n, q⟫_ℝ = 0) (m0 : m ≠ 0) (ms : ⟪m, s⟫_ℝ = 0) (mt : ⟪m, t⟫_ℝ = 0) :
    ¬Blocks p q s t ↔ ∃ ρ : ℚ, (fieldMatrix p q n s t m ρ).PosDef ∨ (-fieldMatrix p q n s t m ρ).PosDef := by
  rw [gen_iff (fits_field h1 d1 n0 np nq) (fits_field h2 d2 m0 ms mt) (st_ne h1).2 (st_ne h2).2]
  constructor
  · rintro ⟨k, h | h⟩
    · rw [gen_line] at h
      obtain ⟨ρ, hρ⟩ := rational_definite (gen_symm 0) cone_symm h
      exact ⟨ρ, Or.inl (by rwa [fieldMatrix, gen_line])⟩
    · rw [gen_line, neg_add, ← neg_smul] at h
      obtain ⟨ρ, hρ⟩ := rational_definite (gen_symm 0).neg cone_symm h
      refine ⟨-ρ, Or.inr ?_⟩
      rw [fieldMatrix, gen_line, neg_add, ← neg_smul]
      push_cast; rwa [neg_neg]
  · rintro ⟨ρ, h⟩; exact ⟨ρ, h⟩

/-- With the orientation of the text (it is enough that `p·q`, `s·t`, `p·s` are positive): positive definite for a rational number, or
equivalently four positive leading principal minors. -/
theorem rational_test (h1 : 0 < ⟪p, q⟫_ℝ) (h2 : 0 < ⟪s, t⟫_ℝ) (h3 : 0 < ⟪p, s⟫_ℝ) (d1 : Different p q) (d2 : Different s t) (n0 : n ≠ 0)
    (np : ⟪n, p⟫_ℝ = 0) (nq : ⟪n, q⟫_ℝ = 0) (m0 : m ≠ 0) (ms : ⟪m, s⟫_ℝ = 0) (mt : ⟪m, t⟫_ℝ = 0) :
    (¬Blocks p q s t ↔ ∃ ρ : ℚ, (fieldMatrix p q n s t m ρ).PosDef) ∧ (¬Blocks p q s t ↔ ∃ ρ : ℚ, MinorsPos (fieldMatrix p q n s t m ρ)) := by
  have k : ¬Blocks p q s t ↔ ∃ ρ : ℚ, (fieldMatrix p q n s t m ρ).PosDef := by
    rw [definite_test h1.ne' h2.ne' d1 d2 n0 np nq m0 ms mt]
    refine exists_congr fun ρ => or_iff_left fun hn => ?_
    have := hn.diag_pos (i := 0)
    have e : (-fieldMatrix p q n s t m ρ) 0 0 = -(⟪p, q⟫_ℝ * ⟪n, n⟫_ℝ * (⟪s, t⟫_ℝ * ⟪m, m⟫_ℝ) * ⟪p, s⟫_ℝ) := rfl
    rw [e] at this
    have n1 : 0 < ⟪n, n⟫_ℝ := real_inner_self_pos.2 n0
    have m1 : 0 < ⟪m, m⟫_ℝ := real_inner_self_pos.2 m0
    have : 0 < ⟪p, q⟫_ℝ * ⟪n, n⟫_ℝ * (⟪s, t⟫_ℝ * ⟪m, m⟫_ℝ) * ⟪p, s⟫_ℝ := by positivity
    linarith
  exact ⟨k, k.trans (exists_congr fun ρ => minors_iff (gen_symm _))⟩

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E}

/-- The entries of the matrix lie in `K`. -/
theorem entries_mem (hG : GramIn K b) (hp : KVec K b p) (hq : KVec K b q) (hn : KVec K b n) (hs : KVec K b s) (ht : KVec K b t) (hm : KVec K b m)
    {k : ℝ} (hk : k ∈ K) (i j : Fin 4) : fieldMatrix p q n s t m k i j ∈ K := by
  have g : ∀ {u v : E}, KVec K b u → KVec K b v → gram u v ∈ K := fun hu hv =>
    K.sub_mem (K.mul_mem (hu.inner hG hu) (hv.inner hG hv)) (K.pow_mem (hu.inner hG hv) 2)
  have g1 := g hp hq; have g2 := g hs ht
  have a1 := K.mul_mem (hp.inner hG hq) (hn.inner hG hn); have a2 := K.mul_mem (hs.inner hG ht) (hm.inner hG hm)
  have two : (2 : ℝ) ∈ K := ofNat_mem K 2
  have e : ∀ {x y z : ℝ}, x ∈ K → y ∈ K → z ∈ K → x * y * z / 2 ∈ K := fun h1 h2 h3 => K.div_mem (K.mul_mem (K.mul_mem h1 h2) h3) two
  have f : ∀ {x y z : ℝ}, x ∈ K → y ∈ K → z ∈ K → x * y * z ∈ K := fun h1 h2 h3 => K.mul_mem (K.mul_mem h1 h2) h3
  have c01 := e a1 g2 (hp.inner hG hm); have c02 := e g1 a2 (hn.inner hG hs)
  have c12 := K.sub_mem (e g1 g2 (hn.inner hG hm)) hk; have c13 := e g1 g2 (hn.inner hG ht); have c23 := e g1 g2 (hq.inner hG hm)
  fin_cases i <;> fin_cases j
  exacts [f a1 a2 (hp.inner hG hs), c01, c02, hk, c01, f a1 g2 (hp.inner hG ht), c12, c13, c02, c12, f g1 a2 (hq.inner hG hs), c23, hk, c13, c23,
    f g1 g2 (hq.inner hG ht)]

/-- **Section 4, the certificate**: for vectors over `K` (metric over `K`) there are normals over `K`; for any such normals the contact problem is
impossible exactly when for one rational number the four leading principal minors, which lie in `K`, are positive. -/
theorem field_certificate (hG : GramIn K b) (hp : KVec K b p) (hq : KVec K b q) (hs : KVec K b s) (ht : KVec K b t) (O : Oriented p q s t) :
    (∃ n m, KVec K b n ∧ KVec K b m ∧ (n ≠ 0 ∧ ⟪n, p⟫_ℝ = 0 ∧ ⟪n, q⟫_ℝ = 0) ∧ m ≠ 0 ∧ ⟪m, s⟫_ℝ = 0 ∧ ⟪m, t⟫_ℝ = 0) ∧
    ∀ n m, KVec K b n → KVec K b m → (n ≠ 0 ∧ ⟪n, p⟫_ℝ = 0 ∧ ⟪n, q⟫_ℝ = 0) → (m ≠ 0 ∧ ⟪m, s⟫_ℝ = 0 ∧ ⟪m, t⟫_ℝ = 0) →
      (∀ (ρ : ℚ) (i j : Fin 4), fieldMatrix p q n s t m ρ i j ∈ K) ∧ (¬Blocks p q s t ↔ ∃ ρ : ℚ, MinorsPos (fieldMatrix p q n s t m ρ)) := by
  obtain ⟨p0, q0, s0, t0⟩ := O.ne
  constructor
  · obtain ⟨k, k0, hk⟩ := exists_scale hG hp hq p0 q0 O.pq
    obtain ⟨l, l0, hl⟩ := exists_scale hG hs ht s0 t0 O.st
    have z : ∀ {a b : E} (c : ℝ), ⟪a, b⟫_ℝ = 0 → ⟪c • a, b⟫_ℝ = 0 := fun c h => by rw [real_inner_smul_left, h, mul_zero]
    exact ⟨_, _, hk, hl, ⟨smul_ne_zero k0 (cr_ne p0 O.pq), z k (cr_l p q), z k (cr_r p q)⟩, smul_ne_zero l0 (cr_ne s0 O.st), z l (cr_l s t),
      z l (cr_r s t)⟩
  · rintro n m hn hm ⟨n0, n1, n2⟩ ⟨m0, m1, m2⟩
    exact ⟨fun ρ => entries_mem hG hp hq hn hs ht hm (SubfieldClass.ratCast_mem K ρ),
      (rational_test O.pos.1 O.pos.2.1 O.pos.2.2.1 O.pq O.st n0 n1 n2 m0 m1 m2).2⟩

end TwoBaseMatrix
