import MateConic.Statement
import LinkedWings.Main

/-! # The two identities (072k) -/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes LinkedWings

namespace MateConic

/-! ### Section 1 -/

/-- `Z'` is at a right angle to `Z` and to the mate `W` of `U`.  If `U,V,Z` lie in one plane for all parameters, one of `V`, `Z`, `Z'` lies in the plane of
`U`. -/
theorem same_base_core {m : E} {U V Z Z' W : ℝ → ℝ → E} (hU : LinForm U) (hV : LinForm V) (hZ : LinForm Z) (hZ' : LinForm Z') (hW : LinForm W)
    (m0 : m ≠ 0) (mU : ∀ s t, ⟪m, U s t⟫_ℝ = 0) (mW : ∀ s t, ⟪m, W s t⟫_ℝ = 0) (UW : ∀ s t, ⟪U s t, W s t⟫_ℝ = 0)
    (UV : ∀ s t, ⟪U s t, V s t⟫_ℝ = 0) (UVZ : ∀ s t, ⟪cr (U s t) (V s t), Z s t⟫_ℝ = 0) (WZ : ∀ s t, ⟪W s t, Z' s t⟫_ℝ = 0)
    (ZZ : ∀ s t, ⟪Z s t, Z' s t⟫_ℝ = 0) :
    (∀ s t, ⟪m, V s t⟫_ℝ = 0) ∨ (∀ s t, ⟪m, Z s t⟫_ℝ = 0) ∨ ∀ s t, ⟪m, Z' s t⟫_ℝ = 0 := by
  by_cases mV : ∀ s t, ⟪m, V s t⟫_ℝ = 0
  · exact Or.inl mV
  right
  -- a parameter at which `Z'` is at a right angle to `m`: there `Z'` is `U`, so `U` and `Z` are at a right angle
  obtain ⟨s, t, hst, h0⟩ := hZ'.meet m
  have UZ : ⟪U s t, Z s t⟫_ℝ = 0 := by
    obtain ⟨r, hr⟩ := parallel m0 (differ_of_orth (hW.ne hst) (mW s t)) (hZ'.ne hst) (sw (mU s t)) (UW s t) h0 (sw (WZ s t))
    rw [hr, real_inner_smul_left, sw (ZZ s t), mul_zero]
  have all := (one_basis_core hU hV hZ mU UV UVZ ⟨s, t, hst, UZ⟩).resolve_left mV
  -- `Z` is `W` for all parameters where it is not on the line of `m`, and `m`, `Z'` or `m`, `Z` have a product that vanishes
  have pr : ∀ s t, ⟪m, Z s t⟫_ℝ * ⟪m, Z' s t⟫_ℝ = 0 := fun s t => by
    by_cases hst : s ≠ 0 ∨ t ≠ 0
    · have U0 := hU.ne hst
      obtain ⟨r, hr⟩ := parallel m0 (differ_of_orth U0 (mU s t)) (hW.ne hst) (u := Z s t - (⟪m, Z s t⟫_ℝ / ⟪m, m⟫_ℝ) • m)
        (by rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ (inner_self_ne_zero.2 m0), real_inner_comm, sub_self])
        (by rw [inner_sub_left, real_inner_smul_left, mU, sw (all s t)]; ring) (sw (mW s t)) (sw (UW s t))
      have h := ZZ s t
      rw [sub_eq_iff_eq_add.1 hr, inner_add_left, real_inner_smul_left, real_inner_smul_left, WZ, mul_zero, zero_add] at h
      have := inner_self_ne_zero (𝕜 := ℝ).2 m0
      field_simp at h; simpa using h
    · push Not at hst
      rw [hst.1, hst.2, LinkedWings.LinForm.zero hZ]; simp
  obtain ⟨a, d, -, eZ⟩ := hZ
  obtain ⟨a', d', -, eZ'⟩ := hZ'
  simp only [eZ, eZ', inner_add_right, real_inner_smul_right] at pr ⊢
  have p1 := pr 1 0; have p2 := pr 0 1; have p3 := pr 1 1
  simp only [one_mul, zero_mul, add_zero, zero_add, mul_eq_zero] at p1 p2
  rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> simp only [p1, p2, mul_zero, add_zero, zero_add, one_mul, mul_eq_zero] at p3 ⊢
  · left; simp
  · rcases p3 with p3 | p3 <;> simp [p3]
  · rcases p3 with p3 | p3 <;> simp [p3]
  · right; simp

/-! ### Section 2 -/

/-- The common normal of the mates of `w` (in the plane of `a`) and of `b × w` (in the plane of `b`). -/
noncomputable def mateNormal (a b w : E) : E := cr (cr a w) (cr b (cr b w))

theorem mateNormal_eq (a b w : E) :
    mateNormal a b w = (⟪b, w⟫_ℝ * ⟪a, b⟫_ℝ) • w - (⟪b, w⟫_ℝ ^ 2 - ⟪b, b⟫_ℝ * ⟪w, w⟫_ℝ) • a + (⟪b, b⟫_ℝ * ⟪a, w⟫_ℝ) • (0 : E) -
      (⟪b, b⟫_ℝ * ⟪a, w⟫_ℝ) • w := by
  apply ext3 <;> simp only [mateNormal, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, cr0, cr1, cr2, dot] <;> ring

/-- **The trace test (1) in coordinates.**  `Y = (k²s² + (h²+k²)t², hks², hkst)`; if `(c·Y)(d·Y) = (c·d)(Y·Y)` for all parameters then `c·d = 0`. -/
theorem conic_poly {c0 c1 c2 d0 d1 d2 h k : ℝ} (h0 : h ≠ 0) (k0 : k ≠ 0)
    (H : ∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) → (c0 * (k ^ 2 * s ^ 2 + (h ^ 2 + k ^ 2) * t ^ 2) + c1 * (h * k * s ^ 2) + c2 * (h * k * (s * t))) *
      (d0 * (k ^ 2 * s ^ 2 + (h ^ 2 + k ^ 2) * t ^ 2) + d1 * (h * k * s ^ 2) + d2 * (h * k * (s * t))) =
      (c0 * d0 + c1 * d1 + c2 * d2) * ((k ^ 2 * s ^ 2 + (h ^ 2 + k ^ 2) * t ^ 2) ^ 2 + (h * k * s ^ 2) ^ 2 + (h * k * (s * t)) ^ 2)) :
    c0 * d0 + c1 * d1 + c2 * d2 = 0 := by
  have n0 : 0 < h ^ 2 + k ^ 2 := by positivity
  have hk : h * k ≠ 0 := mul_ne_zero h0 k0
  have E0 := H 1 0 (by norm_num); have E4 := H 0 1 (by norm_num); have E1 := H 1 1 (by norm_num); have E1' := H 1 (-1) (by norm_num)
  have E2 := H 1 2 (by norm_num)
  -- the five coefficients
  have a4 : c1 * d1 + c2 * d2 = 0 := by
    have : (h ^ 2 + k ^ 2) ^ 2 * (c1 * d1 + c2 * d2) = 0 := by linear_combination -E4
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have a3 : c0 * d2 + c2 * d0 = 0 := by
    have : (6 * (h ^ 2 + k ^ 2) * (h * k)) * (c0 * d2 + c2 * d0) = 0 := by
      linear_combination E2 + 3 * E0 - 12 * E4 - 3 * E1 - E1'
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have a1 : c1 * d2 + c2 * d1 = 0 := by
    have : (h * k) ^ 2 * (c1 * d2 + c2 * d1) = 0 := by
      linear_combination (E1 - E1') / 2 - (h ^ 2 + 2 * k ^ 2) * (h * k) * a3
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  set T := c0 * d0 + c1 * d1 + c2 * d2 with hT
  have a2 : (h ^ 2 + k ^ 2) * (c0 * d1 + c1 * d0) + h * k * (c2 * d2 - T) = 0 := by
    have : (h * k) * ((h ^ 2 + k ^ 2) * (c0 * d1 + c1 * d0) + h * k * (c2 * d2 - T)) = 0 := by
      linear_combination (E1 + E1') / 2 - E0 - E4 + 2 * k ^ 2 * (h ^ 2 + k ^ 2) * a4
    exact (mul_eq_zero.1 this).resolve_left hk
  have a0 : k ^ 2 * (c0 * d1 + c1 * d0) + h * k * (c1 * d1 - T) = 0 := by
    have : (h * k) * (k ^ 2 * (c0 * d1 + c1 * d0) + h * k * (c1 * d1 - T)) = 0 := by linear_combination E0 + k ^ 4 * a4
    exact (mul_eq_zero.1 this).resolve_left hk
  by_contra T0
  have T1 : T = c0 * d0 := by rw [hT]; linear_combination a4
  have cd : c0 * d0 ≠ 0 := T1 ▸ T0
  have c00 : c0 ≠ 0 := left_ne_zero_of_mul cd
  have d00 : d0 ≠ 0 := right_ne_zero_of_mul cd
  -- `e = c2 d2` against `T`
  have r1 : c2 * d2 * (h ^ 2 + 2 * k ^ 2) = -h ^ 2 * T := by
    have : (h * k) * (c2 * d2 * (h ^ 2 + 2 * k ^ 2) + h ^ 2 * T) = 0 := by
      linear_combination k ^ 2 * a2 - (h ^ 2 + k ^ 2) * a0 + (h ^ 2 + k ^ 2) * (h * k) * a4
    linarith [(mul_eq_zero.1 this).resolve_left hk]
  have r2 : c2 ^ 2 * (h ^ 2 + 2 * k ^ 2) = h ^ 2 * c0 ^ 2 := by
    have : d0 * (c2 ^ 2 * (h ^ 2 + 2 * k ^ 2) - h ^ 2 * c0 ^ 2) = 0 := by
      linear_combination (-c0) * r1 + c2 * (h ^ 2 + 2 * k ^ 2) * a3 + h ^ 2 * c0 * T1
    linarith [(mul_eq_zero.1 this).resolve_left d00]
  have c20 : c2 ≠ 0 := by rintro rfl; exact (by positivity : h ^ 2 * c0 ^ 2 ≠ 0) (by rw [← r2]; ring)
  have r3 : c0 * d1 = c1 * d0 := by
    have : c2 * (c0 * d1 - c1 * d0) = 0 := by linear_combination c0 * a1 - c1 * a3
    linarith [(mul_eq_zero.1 this).resolve_left c20]
  have r4 : c1 ^ 2 = c2 ^ 2 := by
    have : d0 * (c1 ^ 2 - c2 ^ 2) = 0 := by linear_combination c0 * a4 - c1 * r3 - c2 * a3
    linarith [(mul_eq_zero.1 this).resolve_left d00]
  have r5 : 2 * (h ^ 2 + k ^ 2) * c1 * c0 = h * k * (c2 ^ 2 + c0 ^ 2) := by
    have : d0 * (2 * (h ^ 2 + k ^ 2) * c1 * c0 - h * k * (c2 ^ 2 + c0 ^ 2)) = 0 := by
      linear_combination c0 * a2 - (h ^ 2 + k ^ 2) * c0 * r3 - h * k * c2 * a3 + h * k * c0 * T1
    linarith [(mul_eq_zero.1 this).resolve_left d00]
  have r6 : c1 * (h ^ 2 + 2 * k ^ 2) = h * k * c0 := by
    have : (2 * (h ^ 2 + k ^ 2) * c0) * (c1 * (h ^ 2 + 2 * k ^ 2) - h * k * c0) = 0 := by
      linear_combination (h ^ 2 + 2 * k ^ 2) * r5 + h * k * r2
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have : (h ^ 2 + 2 * k ^ 2) * (h ^ 2 + k ^ 2) * c2 ^ 2 = 0 := by
    linear_combination (c1 * (h ^ 2 + 2 * k ^ 2) + h * k * c0) * r6 - (h ^ 2 + 2 * k ^ 2) ^ 2 * r4 - k ^ 2 * r2
  exact (by positivity : (h ^ 2 + 2 * k ^ 2) * (h ^ 2 + k ^ 2) * c2 ^ 2 ≠ 0) this

/-- **The conic of the mates is not the conic of a base `y,p,q` with `p`, `q` in fixed planes**: for all `w` in the plane of `a` the relation of the second
cannot hold. -/
theorem conics_differ {a b c d : E} (ab : ⟪a, b⟫_ℝ ≠ 0) (D : Differ a b) (cd : ⟪c, d⟫_ℝ ≠ 0)
    (H : ∀ w, w ≠ 0 → ⟪a, w⟫_ℝ = 0 → ⟪c, mateNormal a b w⟫_ℝ * ⟪d, mateNormal a b w⟫_ℝ = ⟪c, d⟫_ℝ * ⟪mateNormal a b w, mateNormal a b w⟫_ℝ) :
    False := by
  have a0 : a ≠ 0 := by rintro rfl; simp at ab
  have ind : Indep a b := by
    intro s t h
    have t0 : t = 0 := by
      by_contra t0
      exact D (-(t⁻¹ * s)) (by
        have := congrArg (fun p => t⁻¹ • p) h
        simp only [smul_add, smul_smul, inv_mul_cancel₀ t0, one_smul, smul_zero] at this
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this)
    rw [t0, zero_smul, add_zero, smul_eq_zero, or_iff_left a0] at h
    exact ⟨h, t0⟩
  obtain ⟨B, α, β, γ, ha, hc, hB⟩ := adapted (U := fun s t => s • a + t • b) ⟨a, b, ind, fun _ _ => rfl⟩
  have o := orthonormal_iff_ite.1 B.orthonormal
  have e1 := hB 1 0; have e2 := hB 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul] at e1 e2
  have ea : a = α⁻¹ • B 0 := by rw [← e1, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have eb : b = (-(γ⁻¹ * β * α⁻¹)) • B 0 + γ⁻¹ • B 1 := by
    rw [← e2, ea, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hc]; module
  set k := -(γ⁻¹ * β * α⁻¹) with hk
  set h := γ⁻¹ with hh
  set r := α⁻¹ with hr
  have r0 : r ≠ 0 := inv_ne_zero ha
  have h0 : h ≠ 0 := inv_ne_zero hc
  have k0 : k ≠ 0 := fun k0 => ab (by rw [ea, eb, k0]; simp [inner_add_right, real_inner_smul_left, real_inner_smul_right, o])
  clear_value k h r
  refine cd ?_
  rw [onb_inner B]
  refine conic_poly h0 k0 fun s t hst => ?_
  have e : mateNormal a b (s • B 1 + t • B 2) = r • ((k ^ 2 * s ^ 2 + (h ^ 2 + k ^ 2) * t ^ 2) • B 0 + (h * k * s ^ 2) • B 1 + (h * k * (s * t)) • B 2) := by
    rw [mateNormal_eq]
    have i1 : ⟪b, s • B 1 + t • B 2⟫_ℝ = h * s := by rw [eb]; simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, o, mul_comm]
    have i2 : ⟪a, b⟫_ℝ = r * k := by rw [ea, eb]; simp [mul_comm, inner_add_right, real_inner_smul_left, real_inner_smul_right, o]
    have i3 : ⟪b, b⟫_ℝ = h ^ 2 + k ^ 2 := by
      rw [eb]; rw [onb_inner B]; simp [inner_add_right, real_inner_smul_right, o]; ring
    have i4 : ⟪s • B 1 + t • B 2, s • B 1 + t • B 2⟫_ℝ = s ^ 2 + t ^ 2 := by
      rw [onb_inner B]; simp [inner_add_right, real_inner_smul_right, o]; ring
    have i5 : ⟪a, s • B 1 + t • B 2⟫_ℝ = 0 := by rw [ea]; simp [inner_add_right, real_inner_smul_left, real_inner_smul_right, o]
    rw [i1, i2, i3, i4, i5, ea]; module
  have := H (s • B 1 + t • B 2) (fun h => ?_) (by rw [ea]; simp [inner_add_right, real_inner_smul_left, real_inner_smul_right, o])
  · rw [e] at this
    have r2 : r ^ 2 ≠ 0 := pow_ne_zero _ r0
    refine mul_left_cancel₀ r2 ?_
    simp only [real_inner_smul_right, real_inner_smul_left, inner_add_right, inner_add_left, o, onb_inner B c d] at this
    simp at this
    rw [real_inner_comm (B 0) c, real_inner_comm (B 1) c, real_inner_comm (B 2) c, real_inner_comm (B 0) d, real_inner_comm (B 1) d,
      real_inner_comm (B 2) d] at this
    linear_combination this
  · have h1 := congrArg (fun p => ⟪B 1, p⟫_ℝ) h; have h2 := congrArg (fun p => ⟪B 2, p⟫_ℝ) h
    simp [inner_add_right, real_inner_smul_right, o] at h1 h2
    simp [h1, h2] at hst

end MateConic
