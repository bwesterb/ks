import LinkedWings.Polys

/-! # The identities of 072i for moving rays in space -/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes

namespace LinkedWings

theorem onb_inner (B : OrthonormalBasis (Fin 3) ℝ E) (p q : E) :
    ⟪p, q⟫_ℝ = ⟪B 0, p⟫_ℝ * ⟪B 0, q⟫_ℝ + ⟪B 1, p⟫_ℝ * ⟪B 1, q⟫_ℝ + ⟪B 2, p⟫_ℝ * ⟪B 2, q⟫_ℝ := by
  rw [← B.sum_inner_mul_inner, Fin.sum_univ_three]; simp only [real_inner_comm p]

theorem frame_ext (B : OrthonormalBasis (Fin 3) ℝ E) {p : E} (h : ∀ i, ⟪B i, p⟫_ℝ = 0) : p = 0 :=
  inner_self_eq_zero (𝕜 := ℝ).1 (by rw [onb_inner B, h 0, h 1, h 2]; ring)

/-- An orthonormal frame `B` and a linear change of the parameters after which `U = s B₀ + t B₁`. -/
theorem adapted {U : ℝ → ℝ → E} (h : LinForm U) : ∃ (B : OrthonormalBasis (Fin 3) ℝ E) (α β γ : ℝ), α ≠ 0 ∧ γ ≠ 0 ∧
    ∀ s t, U (α * s + β * t) (γ * t) = s • B 0 + t • B 1 := by
  obtain ⟨a, d, hi, hU⟩ := h
  have a0 : a ≠ 0 := by rintro rfl; exact one_ne_zero (hi 1 0 (by simp)).1
  have na : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 a0
  have aa : ⟪a, a⟫_ℝ = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
  set e := d - (⟪a, d⟫_ℝ / ‖a‖ ^ 2) • a with he
  have e0 : e ≠ 0 := fun h0 => one_ne_zero (hi (-(⟪a, d⟫_ℝ / ‖a‖ ^ 2)) 1 (by rw [← h0, he]; module)).2
  have ne : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 e0
  have ae : ⟪a, e⟫_ℝ = 0 := by rw [he, inner_sub_right, real_inner_smul_right, aa]; field_simp; ring
  let v : Fin 3 → E := ![‖a‖⁻¹ • a, ‖e‖⁻¹ • e, 0]
  have ho : Orthonormal ℝ (({0, 1} : Set (Fin 3)).restrict v) := by
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    · rcases hi with rfl | rfl
      · show ‖‖a‖⁻¹ • a‖ = 1; simp [norm_smul, na]
      · show ‖‖e‖⁻¹ • e‖ = 1; simp [norm_smul, ne]
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · show ⟪‖a‖⁻¹ • a, ‖e‖⁻¹ • e⟫_ℝ = 0; rw [real_inner_smul_left, real_inner_smul_right, ae]; ring
      · show ⟪‖e‖⁻¹ • e, ‖a‖⁻¹ • a⟫_ℝ = 0; rw [real_inner_smul_left, real_inner_smul_right, sw ae]; ring
      · exact absurd rfl hij
  obtain ⟨B, hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have B0 : B 0 = ‖a‖⁻¹ • a := hB 0 (by simp)
  have B1 : B 1 = ‖e‖⁻¹ • e := hB 1 (by simp)
  refine ⟨B, ‖a‖⁻¹, -(‖e‖⁻¹ * (⟪a, d⟫_ℝ / ‖a‖ ^ 2)), ‖e‖⁻¹, inv_ne_zero na, inv_ne_zero ne, fun s t => ?_⟩
  rw [hU, B0, B1, he]; module

/-- Coordinates of a linear form in the frame, with the new parameters. -/
theorem coords (B : OrthonormalBasis (Fin 3) ℝ E) {α β γ : ℝ} (ha : α ≠ 0) (hc : γ ≠ 0) {F : ℝ → ℝ → E} (h : LinForm F) :
    ∃ f g : Fin 3 → ℝ, Ind f g ∧ ∀ s t i, ⟪B i, F (α * s + β * t) (γ * t)⟫_ℝ = s * f i + t * g i := by
  have h' := h
  obtain ⟨a, d, -, hF⟩ := h
  have ex : ∀ s t i, ⟪B i, F (α * s + β * t) (γ * t)⟫_ℝ = s * (α * ⟪B i, a⟫_ℝ) + t * (β * ⟪B i, a⟫_ℝ + γ * ⟪B i, d⟫_ℝ) := fun s t i => by
    rw [hF, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  refine ⟨_, _, fun s t hz => ?_, ex⟩
  by_contra hcon
  refine h'.ne (s := α * s + β * t) (t := γ * t) ?_ (frame_ext B fun i => ?_)
  · by_cases t0 : t = 0
    · left; rw [t0, mul_zero, add_zero]; exact mul_ne_zero ha fun s0 => hcon ⟨s0, t0⟩
    · right; exact mul_ne_zero hc t0
  · rw [ex]; exact hz i

/-- The change of parameters is invertible. -/
theorem subst_all {α β γ : ℝ} (ha : α ≠ 0) (hc : γ ≠ 0) {S : ℝ → ℝ → Prop} (h : ∀ s t, S (α * s + β * t) (γ * t)) (s t : ℝ) : S s t := by
  have := h ((s - β * (t / γ)) / α) (t / γ)
  rwa [mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hc, sub_add_cancel] at this

/-- If `w ≠ 0` is at right angles to three vectors, their determinant is 0. -/
theorem det_zero {w0 w1 w2 u0 u1 u2 v0 v1 v2 z0 z1 z2 : ℝ} (h : ¬(w0 = 0 ∧ w1 = 0 ∧ w2 = 0)) (hu : w0 * u0 + w1 * u1 + w2 * u2 = 0)
    (hv : w0 * v0 + w1 * v1 + w2 * v2 = 0) (hz : w0 * z0 + w1 * z1 + w2 * z2 = 0) :
    (u1 * v2 - u2 * v1) * z0 + (u2 * v0 - u0 * v2) * z1 + (u0 * v1 - u1 * v0) * z2 = 0 := by
  by_contra hd
  have e0 : w0 * ((u1 * v2 - u2 * v1) * z0 + (u2 * v0 - u0 * v2) * z1 + (u0 * v1 - u1 * v0) * z2) = 0 := by
    linear_combination (v1 * z2 - v2 * z1) * hu - (u1 * z2 - u2 * z1) * hv + (u1 * v2 - u2 * v1) * hz
  have e1 : w1 * ((u1 * v2 - u2 * v1) * z0 + (u2 * v0 - u0 * v2) * z1 + (u0 * v1 - u1 * v0) * z2) = 0 := by
    linear_combination (v2 * z0 - v0 * z2) * hu - (u2 * z0 - u0 * z2) * hv + (u2 * v0 - u0 * v2) * hz
  have e2 : w2 * ((u1 * v2 - u2 * v1) * z0 + (u2 * v0 - u0 * v2) * z1 + (u0 * v1 - u1 * v0) * z2) = 0 := by
    linear_combination (v0 * z1 - v1 * z0) * hu - (u0 * z1 - u1 * z0) * hv + (u0 * v1 - u1 * v0) * hz
  exact h ⟨(mul_eq_zero.1 e0).resolve_right hd, (mul_eq_zero.1 e1).resolve_right hd, (mul_eq_zero.1 e2).resolve_right hd⟩

variable {m : E} {U V Z P Q R W : ℝ → ℝ → E}

/-- The third vector of the frame is normal to the plane of `U`. -/
theorem frame_normal {B : OrthonormalBasis (Fin 3) ℝ E} {α β γ : ℝ} (hB : ∀ s t, U (α * s + β * t) (γ * t) = s • B 0 + t • B 1)
    (mU : ∀ s t, ⟪m, U s t⟫_ℝ = 0) : m = ⟪B 2, m⟫_ℝ • B 2 := by
  have h0 := mU (α * 1 + β * 0) (γ * 0); have h1 := mU (α * 0 + β * 1) (γ * 1)
  rw [hB] at h0 h1
  simp only [one_smul, zero_smul, add_zero, zero_add] at h0 h1
  conv_lhs => rw [← B.sum_repr m]
  simp only [Fin.sum_univ_three, B.repr_apply_apply]
  rw [sw h0, sw h1]; simp

theorem coord_U {B : OrthonormalBasis (Fin 3) ℝ E} (s t : ℝ) :
    ⟪B 0, s • B 0 + t • B 1⟫_ℝ = s ∧ ⟪B 1, s • B 0 + t • B 1⟫_ℝ = t ∧ ⟪B 2, s • B 0 + t • B 1⟫_ℝ = 0 := by
  have := orthonormal_iff_ite.1 B.orthonormal
  refine ⟨?_, ?_, ?_⟩ <;> simp [inner_add_right, real_inner_smul_right, this]

/-- **072i, section 2.**  If `U, V, Z` lie in one plane for all parameters, `V` is not in the plane of `U`, and `U`, `Z` are at a right angle for
one parameter, then for all. -/
theorem one_basis_core (hU : LinForm U) (hV : LinForm V) (hZ : LinForm Z) (mU : ∀ s t, ⟪m, U s t⟫_ℝ = 0)
    (UV : ∀ s t, ⟪U s t, V s t⟫_ℝ = 0) (UVZ : ∀ s t, ⟪cr (U s t) (V s t), Z s t⟫_ℝ = 0)
    (h1 : ∃ s t, (s ≠ 0 ∨ t ≠ 0) ∧ ⟪U s t, Z s t⟫_ℝ = 0) : (∀ s t, ⟪m, V s t⟫_ℝ = 0) ∨ ∀ s t, ⟪U s t, Z s t⟫_ℝ = 0 := by
  obtain ⟨B, α, β, γ, ha, hc, hB⟩ := adapted hU
  obtain ⟨v, v', iv, ev⟩ := coords B (β := β) ha hc hV
  obtain ⟨z, z', iz, ez⟩ := coords B (β := β) ha hc hZ
  have uz : ∀ s t, ⟪U (α * s + β * t) (γ * t), Z (α * s + β * t) (γ * t)⟫_ℝ = s * (s * z 0 + t * z' 0) + t * (s * z 1 + t * z' 1) := fun s t => by
    rw [onb_inner B, hB, (coord_U s t).1, (coord_U s t).2.1, (coord_U s t).2.2, ez, ez]; ring
  have uv : ∀ s t, s * (s * v 0 + t * v' 0) + t * (s * v 1 + t * v' 1) = 0 := fun s t => by
    have := UV (α * s + β * t) (γ * t)
    rw [onb_inner B, hB, (coord_U s t).1, (coord_U s t).2.1, (coord_U s t).2.2, ev, ev] at this; linarith
  have hd : ∀ s t, t * (s * v 2 + t * v' 2) * (s * z 0 + t * z' 0) - s * (s * v 2 + t * v' 2) * (s * z 1 + t * z' 1) +
      (s * (s * v 1 + t * v' 1) - t * (s * v 0 + t * v' 0)) * (s * z 2 + t * z' 2) = 0 := fun s t => by
    by_cases h0 : s = 0 ∧ t = 0
    · rw [h0.1, h0.2]; ring
    have h0 : s ≠ 0 ∨ t ≠ 0 := by tauto
    have hst : α * s + β * t ≠ 0 ∨ γ * t ≠ 0 := by
      by_cases t0 : t = 0
      · left; rw [t0, mul_zero, add_zero]; exact mul_ne_zero ha (h0.resolve_right fun h => h t0)
      · right; exact mul_ne_zero hc t0
    set w := cr (U (α * s + β * t) (γ * t)) (V (α * s + β * t) (γ * t)) with hw
    have w0 : w ≠ 0 := cr_ne (hU.ne hst) (differ_of_orth (hV.ne hst) (UV _ _))
    have e1 := cr_left (U (α * s + β * t) (γ * t)) (V (α * s + β * t) (γ * t))
    have e2 := cr_right (U (α * s + β * t) (γ * t)) (V (α * s + β * t) (γ * t))
    have e3 := UVZ (α * s + β * t) (γ * t)
    rw [← hw, onb_inner B] at e1 e2 e3
    rw [hB, (coord_U s t).1, (coord_U s t).2.1, (coord_U s t).2.2] at e1
    rw [ev, ev, ev] at e2
    rw [ez, ez, ez] at e3
    have := det_zero (fun h => w0 (frame_ext B fun i => by
      fin_cases i; exacts [h.1, h.2.1, h.2.2])) e1 e2 e3
    linarith
  rcases one_basis_poly iv (fun t => by have := uv 1 t; linarith) hd with h | ⟨k, hk⟩
  · left
    rw [frame_normal hB mU]
    refine subst_all (β := β) ha hc fun s t => ?_
    rw [real_inner_smul_left, ev, h.1, h.2]; ring
  · right
    have k0 : k = 0 := by
      obtain ⟨s, t, hst, h⟩ := h1
      refine subst_all (β := β) ha hc (S := fun s t => (s ≠ 0 ∨ t ≠ 0) → ⟪U s t, Z s t⟫_ℝ = 0 → k = 0) (fun s t hst h => ?_) s t hst h
      rw [uz, hk] at h
      refine (mul_eq_zero.1 h).resolve_right fun h0 => ?_
      have s0 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      have t0 : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      simp [s0, t0] at hst
    refine subst_all (β := β) ha hc fun s t => ?_
    rw [uz, hk, k0, zero_mul]

/-- **072i, section 3.**  `W` is the mate of `U` in the plane with normal `m`.  Suppose the common normals of `U,V` and of `P,Q` are at a right angle for
all parameters, and `W` is at a right angle to `P` (first contact) or to the mate `R` of `P` in the plane with normal `h` (second contact).  Then one of the other rays is in the
plane of `U` for all parameters. -/
theorem two_bases_core (hU : LinForm U) (hV : LinForm V) (hP : LinForm P) (hQ : LinForm Q) (hR : LinForm R) (hW : LinForm W)
    (mU : ∀ s t, ⟪m, U s t⟫_ℝ = 0) (mW : ∀ s t, ⟪m, W s t⟫_ℝ = 0) (m0 : m ≠ 0)
    (UW : ∀ s t, ⟪U s t, W s t⟫_ℝ = 0) (UV : ∀ s t, ⟪U s t, V s t⟫_ℝ = 0) (PQ : ∀ s t, ⟪P s t, Q s t⟫_ℝ = 0)
    (XY : ∀ s t, ⟪cr (U s t) (V s t), cr (P s t) (Q s t)⟫_ℝ = 0)
    (con : (∀ s t, ⟪W s t, P s t⟫_ℝ = 0) ∨ ((∀ s t, ⟪W s t, R s t⟫_ℝ = 0) ∧ (∀ s t, ⟪P s t, R s t⟫_ℝ = 0) ∧
      ∃ h : E, h ≠ 0 ∧ (∀ s t, ⟪h, P s t⟫_ℝ = 0) ∧ ∀ s t, ⟪h, R s t⟫_ℝ = 0)) :
    (∀ s t, ⟪m, V s t⟫_ℝ = 0) ∨ (∀ s t, ⟪m, P s t⟫_ℝ = 0) ∨ ((∀ s t, ⟪W s t, P s t⟫_ℝ = 0) ∧ ∀ s t, ⟪m, Q s t⟫_ℝ = 0) ∨
      ((∀ s t, ⟪W s t, R s t⟫_ℝ = 0) ∧ ∀ s t, ⟪m, R s t⟫_ℝ = 0) := by
  obtain ⟨B, α, β, γ, ha, hc, hB⟩ := adapted hU
  obtain ⟨v, v', iv, ev⟩ := coords B (β := β) ha hc hV
  obtain ⟨p, p', ip, ep⟩ := coords B (β := β) ha hc hP
  obtain ⟨q, q', iq, eq⟩ := coords B (β := β) ha hc hQ
  obtain ⟨r, r', ir, er⟩ := coords B (β := β) ha hc hR
  have em := frame_normal hB mU
  have m2 : ⟪B 2, m⟫_ℝ ≠ 0 := fun h => m0 (by rw [em, h, zero_smul])
  -- a right angle with `U`
  have ru : ∀ F : ℝ → ℝ → E, ∀ s t, ⟪U (α * s + β * t) (γ * t), F (α * s + β * t) (γ * t)⟫_ℝ =
      s * ⟪B 0, F (α * s + β * t) (γ * t)⟫_ℝ + t * ⟪B 1, F (α * s + β * t) (γ * t)⟫_ℝ := fun F s t => by
    rw [onb_inner B, hB, (coord_U s t).1, (coord_U s t).2.1, (coord_U s t).2.2]; ring
  -- a right angle with the mate `W`
  have rw' : ∀ F : ℝ → ℝ → E, (∀ s t, ⟪W s t, F s t⟫_ℝ = 0) → ∀ t, -t * ⟪B 0, F (α * 1 + β * t) (γ * t)⟫_ℝ + ⟪B 1, F (α * 1 + β * t) (γ * t)⟫_ℝ = 0 := by
    intro F hF t
    have hst : α * 1 + β * t ≠ 0 ∨ γ * t ≠ 0 := by
      by_cases t0 : t = 0
      · left; rw [t0, mul_zero, add_zero]; exact mul_ne_zero ha one_ne_zero
      · right; exact mul_ne_zero hc t0
    have w0 := hW.ne hst
    have h1 := UW (α * 1 + β * t) (γ * t)
    have h2 := mW (α * 1 + β * t) (γ * t)
    have h3 := hF (α * 1 + β * t) (γ * t)
    rw [ru] at h1
    rw [em, real_inner_smul_left, mul_eq_zero, or_iff_right m2] at h2
    rw [onb_inner B, h2] at h3
    generalize W (α * 1 + β * t) (γ * t) = w at *
    have b1 : ⟪B 1, w⟫_ℝ ≠ 0 := fun h => w0 (frame_ext B fun i => by
      fin_cases i; exacts [by rw [h] at h1; simpa using h1, h, h2])
    refine (mul_eq_zero.1 (?_ : ⟪B 1, w⟫_ℝ * _ = 0)).resolve_left b1
    linear_combination h3 - ⟪B 0, F (α * 1 + β * t) (γ * t)⟫_ℝ * h1
  -- a right angle in coordinates
  have two : ∀ {F G : ℝ → ℝ → E} {f f' g g' : Fin 3 → ℝ}, (∀ s t i, ⟪B i, F (α * s + β * t) (γ * t)⟫_ℝ = s * f i + t * f' i) →
      (∀ s t i, ⟪B i, G (α * s + β * t) (γ * t)⟫_ℝ = s * g i + t * g' i) → (∀ s t, ⟪F s t, G s t⟫_ℝ = 0) →
      cv f f' 0 * cv g g' 0 + cv f f' 1 * cv g g' 1 + cv f f' 2 * cv g g' 2 = 0 := fun {F G f f' g g'} hf hg h => lift2 fun t => by
    have := h (α * 1 + β * t) (γ * t)
    rw [onb_inner B] at this; simp only [hf, hg] at this; linarith
  have fin : ∀ {F : ℝ → ℝ → E} {f f' : Fin 3 → ℝ}, (∀ s t i, ⟪B i, F (α * s + β * t) (γ * t)⟫_ℝ = s * f i + t * f' i) →
      f 2 = 0 ∧ f' 2 = 0 → ∀ s t, ⟪m, F s t⟫_ℝ = 0 := fun {F f f'} hf h => by
    refine subst_all (β := β) ha hc fun s t => ?_
    rw [em, real_inner_smul_left, hf, h.1, h.2]; ring
  have hv : ∀ t, (v 0 + t * v' 0) + t * (v 1 + t * v' 1) = 0 := fun t => by
    have := UV (α * 1 + β * t) (γ * t)
    rw [ru, ev, ev] at this; linarith
  have xy := lift4 (v := v) (v' := v') (p := p) (p' := p') (q := q) (q' := q') fun t => by
    have := XY (α * 1 + β * t) (γ * t)
    rw [binet, ru, ru, onb_inner B (V _ _), onb_inner B (V _ _)] at this
    simp only [ev, ep, eq] at this; linarith
  have pq := two ep eq PQ
  rcases con with hP1 | ⟨hR1, PR, h, h0, hP2, hR2⟩
  · have := rw' P hP1
    simp only [ep] at this
    rcases two_bases_poly₁ ip hv (fun t => by have := this t; linarith) pq xy with h | h | h
    exacts [Or.inl (fin ev h), Or.inr (Or.inl (fin ep h)), Or.inr (Or.inr (Or.inl ⟨hP1, fin eq h⟩))]
  · have := rw' R hR1
    simp only [er] at this
    have cst : ∀ {F : ℝ → ℝ → E} {f f' : Fin 3 → ℝ}, (∀ s t i, ⟪B i, F (α * s + β * t) (γ * t)⟫_ℝ = s * f i + t * f' i) →
        (∀ s t, ⟪h, F s t⟫_ℝ = 0) → (⟪B 0, h⟫_ℝ : ℂ) * cv f f' 0 + (⟪B 1, h⟫_ℝ : ℂ) * cv f f' 1 + (⟪B 2, h⟫_ℝ : ℂ) * cv f f' 2 = 0 := by
      intro F f f' hf hF
      have h1 := hF (α * 1 + β * 0) (γ * 0); have h2 := hF (α * 0 + β * 1) (γ * 1)
      rw [onb_inner B] at h1 h2
      simp only [hf] at h1 h2
      have h1 : ⟪B 0, h⟫_ℝ * f 0 + ⟪B 1, h⟫_ℝ * f 1 + ⟪B 2, h⟫_ℝ * f 2 = 0 := by linarith
      have h2 : ⟪B 0, h⟫_ℝ * f' 0 + ⟪B 1, h⟫_ℝ * f' 1 + ⟪B 2, h⟫_ℝ * f' 2 = 0 := by linarith
      have h1 := congrArg (fun r : ℝ => (r : ℂ)) h1; have h2 := congrArg (fun r : ℝ => (r : ℂ)) h2
      push_cast at h1 h2
      simp only [cv]; linear_combination h1 + Complex.I * h2
    rcases two_bases_poly₂ (h := fun i => ⟪B i, h⟫_ℝ) ip iq ir (by
        by_contra hcon; push Not at hcon
        exact h0 (frame_ext B fun i => by exact hcon i))
      hv (fun t => by have := this t; linarith) pq (two ep er PR) (cst ep hP2) (cst er hR2) xy with h | h | h
    exacts [Or.inl (fin ev h), Or.inr (Or.inr (Or.inr ⟨hR1, fin er h⟩)), Or.inr (Or.inl (fin ep h))]

end LinkedWings
