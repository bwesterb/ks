import LoopSeries.Space

/-!
# Directions in the plane at a right angle to a ray
-/

open Finset
open scoped InnerProductSpace
open TriangleRules Cutting

namespace LoopSeries

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The unit vector at the angle `θ` in the plane with the orthonormal basis `e, f`. -/
noncomputable def dir (e f : E) (θ : ℝ) : E := Real.cos θ • e + Real.sin θ • f

section
variable {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ef : ⟪e, f⟫_ℝ = 0)
include he hf ef

theorem dir_inner (θ α : ℝ) : ⟪dir e f θ, dir e f α⟫_ℝ = Real.cos (α - θ) := by
  have fe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm, ef]
  simp only [dir, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ef, fe, real_inner_self_eq_norm_sq, he, hf,
    Real.cos_sub]
  ring

theorem dir_norm (θ : ℝ) : ‖dir e f θ‖ = 1 := by
  have h := dir_inner he hf ef θ θ
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (dir e f θ)]

theorem proj_dir {θ α r : ℝ} (hr : r ≠ 0) : proj (dir e f θ) (r • dir e f α) = Real.cos (α - θ) ^ 2 := by
  unfold proj
  simp only [real_inner_smul_left, real_inner_smul_right, dir_inner he hf ef, sub_self, Real.cos_zero]
  field_simp

omit he hf ef in
theorem dir_turn (θ θ' : ℝ) : dir e f θ' = Real.cos (θ' - θ) • dir e f θ + Real.sin (θ' - θ) • dir e f (θ + Real.pi / 2) := by
  simp only [dir, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub, Real.sin_sub, smul_add, smul_smul]
  have h := Real.cos_sq_add_sin_sq θ
  have e1 : Real.cos θ' = (Real.cos θ' * Real.cos θ + Real.sin θ' * Real.sin θ) * Real.cos θ
      + (Real.sin θ' * Real.cos θ - Real.cos θ' * Real.sin θ) * -Real.sin θ := by linear_combination -Real.cos θ' * h
  have e2 : Real.sin θ' = (Real.cos θ' * Real.cos θ + Real.sin θ' * Real.sin θ) * Real.sin θ
      + (Real.sin θ' * Real.cos θ - Real.cos θ' * Real.sin θ) * Real.cos θ := by linear_combination -Real.sin θ' * h
  conv_lhs => rw [e1, e2]
  module

/-- Near every direction of the plane there is one that is on no ray and is not the normal of an orthogonal pair of rays. -/
theorem exists_direction [Finite V] (hx : IsRays x) (θ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ θ, |θ - θ₀| < δ ∧ (∀ v (r : ℝ), dir e f θ ≠ r • x v) ∧
    ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → ⟪dir e f θ, x v⟫_ℝ ≠ 0 ∨ ⟪dir e f θ, x w⟫_ℝ ≠ 0 := by
  classical
  set η := min δ 1
  have η0 : 0 < η := lt_min hδ one_pos
  let B : V ⊕ V × V → Set ℝ := Sum.elim (fun v => {θ | ∃ r : ℝ, dir e f θ = r • x v})
    fun z => {θ | z.1 ≠ z.2 ∧ ⟪x z.1, x z.2⟫_ℝ = 0 ∧ ⟪dir e f θ, x z.1⟫_ℝ = 0 ∧ ⟪dir e f θ, x z.2⟫_ℝ = 0}
  let I := Set.Ioo (θ₀ - η) (θ₀ + η)
  have close : ∀ θ ∈ I, ∀ θ' ∈ I, Real.sin (θ' - θ) = 0 → θ = θ' := by
    intro θ h θ' h' hs
    have := min_le_right δ 1
    have pi := Real.two_le_pi
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [h.1, h.2, h'.1, h'.2]) (by linarith [h.1, h.2, h'.1, h'.2])).1 hs
    linarith
  have sub : ∀ k, (B k ∩ I).Subsingleton := by
    rintro (v | ⟨v, w⟩) θ ⟨hB, hI⟩ θ' ⟨hB', hI'⟩
    · obtain ⟨r, hr⟩ := hB
      obtain ⟨s, hs⟩ := hB'
      refine close θ hI θ' hI' ?_
      have n1 : ⟪dir e f θ, dir e f (θ + Real.pi / 2)⟫_ℝ = 0 := by rw [dir_inner he hf ef]; simp
      have n2 : ⟪dir e f θ', dir e f (θ + Real.pi / 2)⟫_ℝ = Real.sin (θ' - θ) := by
        rw [dir_inner he hf ef, ← Real.cos_pi_div_two_sub]; congr 1; ring
      have r0 : r ≠ 0 := by
        rintro rfl
        have := dir_norm he hf ef θ
        rw [hr, zero_smul, norm_zero] at this; norm_num at this
      rw [hr, real_inner_smul_left] at n1
      rw [← n2, hs, real_inner_smul_left, (mul_eq_zero.1 n1).resolve_left r0, mul_zero]
    · obtain ⟨-, hvw, h1, h2⟩ := hB
      obtain ⟨-, -, h1', h2'⟩ := hB'
      refine close θ hI θ' hI' ?_
      by_contra hs
      rw [dir_turn θ θ', inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1' h2'
      simp only at h1 h2 h1' h2' hvw
      rw [h1, mul_zero, zero_add] at h1'
      rw [h2, mul_zero, zero_add] at h2'
      have k1 := (mul_eq_zero.1 h1').resolve_left hs
      have k2 := (mul_eq_zero.1 h2').resolve_left hs
      have n1 : ⟪dir e f θ, dir e f (θ + Real.pi / 2)⟫_ℝ = 0 := by rw [dir_inner he hf ef]; simp
      have nz : ∀ β, dir e f β ≠ 0 := fun β h => by have := dir_norm he hf ef β; rw [h, norm_zero] at this; norm_num at this
      refine no_four (f := ![dir e f θ, dir e f (θ + Real.pi / 2), x v, x w]) ?_ ?_
      · intro i; fin_cases i
        exacts [nz _, nz _, hx.ne_zero v, hx.ne_zero w]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (rw [real_inner_comm]; assumption)
  have fin : (⋃ k, B k ∩ I).Finite := Set.finite_iUnion fun k => (sub k).finite
  obtain ⟨θ, hI, hn⟩ := (Set.Ioo_infinite (show θ₀ - η < θ₀ + η by linarith)).exists_notMem_finite fin
  have hn' : ∀ k, θ ∉ B k := fun k hk => hn (Set.mem_iUnion.2 ⟨k, hk, hI⟩)
  refine ⟨θ, ?_, fun v r h => hn' (.inl v) ⟨r, h⟩, fun v w hvw h0 => ?_⟩
  · have := min_le_left δ 1
    rw [abs_lt]; constructor <;> linarith [hI.1, hI.2]
  · by_contra hc
    push Not at hc
    exact hn' (.inr (v, w)) ⟨hvw, h0, hc.1, hc.2⟩

/-- **Condition (4) of 083b gives a direction**: if `m - |∑ exp (2 i α_y)| < 4`, some `u` in the plane has `∑ (1 - (u·y)²)/2 < 1`, and it
avoids all rays and all normals of orthogonal pairs. -/
theorem exists_small [Finite V] (hx : IsRays x) (N : Finset V) {α r : V → ℝ} (hr : ∀ y ∈ N, x y = r y • dir e f (α y))
    (h4 : (N.card : ℝ) - ‖∑ y ∈ N, Complex.exp (2 * α y * Complex.I)‖ < 4) :
    ∃ θ, (∑ y ∈ N, (1 - proj (dir e f θ) (x y)) / 2 < 1) ∧ (∀ v (r : ℝ), dir e f θ ≠ r • x v) ∧
      ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → ⟪dir e f θ, x v⟫_ℝ ≠ 0 ∨ ⟪dir e f θ, x w⟫_ℝ ≠ 0 := by
  set S := ∑ y ∈ N, Complex.exp (2 * α y * Complex.I)
  let F : ℝ → ℝ := fun θ => ∑ y ∈ N, (1 - Real.cos (α y - θ) ^ 2) / 2
  have eF : ∀ θ, ∑ y ∈ N, (1 - proj (dir e f θ) (x y)) / 2 = F θ := fun θ => sum_congr rfl fun y hy => by
    have r0 : r y ≠ 0 := by
      intro h; have := hr y hy; rw [h, zero_smul] at this; exact hx.ne_zero y this
    rw [hr y hy, proj_dir he hf ef r0]
  have e2 : F (S.arg / 2) = ((N.card : ℝ) - ‖S‖) / 4 := by
    have h1 : ∑ y ∈ N, Real.cos (2 * α y - S.arg) = ‖S‖ := by
      have h2 : S * Complex.exp (-(S.arg * Complex.I)) = ‖S‖ := by
        have e := Complex.norm_mul_exp_arg_mul_I S
        calc S * Complex.exp (-(S.arg * Complex.I)) = ‖S‖ * Complex.exp (S.arg * Complex.I) * Complex.exp (-(S.arg * Complex.I)) := by rw [e]
          _ = ‖S‖ := by rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      have h3 := congrArg Complex.re h2
      rw [Complex.ofReal_re, sum_mul, Complex.re_sum] at h3
      rw [← h3]
      refine sum_congr rfl fun y _ => ?_
      rw [← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]; congr 2; push_cast; ring
    have h2 : ∀ y ∈ N, (1 - Real.cos (α y - S.arg / 2) ^ 2) / 2 = (1 - Real.cos (2 * α y - S.arg)) / 4 := fun y _ => by
      rw [show 2 * α y - S.arg = 2 * (α y - S.arg / 2) by ring, Real.cos_two_mul]; ring
    change ∑ y ∈ N, (1 - Real.cos (α y - S.arg / 2) ^ 2) / 2 = _
    rw [sum_congr rfl h2, ← sum_div, sum_sub_distrib, h1]; simp
  have hc : Continuous F := by fun_prop
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_lt continuousAt_const (show F (S.arg / 2) < 1 by rw [e2]; linarith))
  obtain ⟨θ, h1, h2, h3⟩ := exists_direction he hf ef hx (S.arg / 2) δ0
  exact ⟨θ, by rw [eF]; exact hδ (by rwa [Real.dist_eq]), h2, h3⟩

end

/-- Four complex numbers of norm one with sum zero: the first is the negative of another one. -/
theorem four_units {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (h : a + b + c + d = 0) :
    a = -b ∨ a = -c ∨ a = -d := by
  have inv : ∀ {z : ℂ}, ‖z‖ = 1 → z * (starRingEnd ℂ) z = 1 := fun {z} hz => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have h' := congrArg (starRingEnd ℂ) h
  simp only [map_add, map_zero] at h'
  have key : (a + b) * (a + c) * (a + d) = 0 := by
    have e3 : b * c * d + a * c * d + a * b * d + a * b * c = 0 := by
      linear_combination (a * b * c * d) * h' - b * c * d * inv ha - a * c * d * inv hb - a * b * d * inv hc - a * b * c * inv hd
    linear_combination a ^ 2 * h + e3
  rcases mul_eq_zero.1 key with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (eq_neg_of_add_eq_zero_left h2)
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))

theorem unit_exp (t : ℝ) : ‖Complex.exp (2 * t * Complex.I)‖ = 1 := by
  have := Complex.norm_exp_ofReal_mul_I (2 * t); push_cast at this; exact this

/-- Opposite values of `exp (2 i α)` belong to orthogonal directions. -/
theorem orth_of_opposite {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ef : ⟪e, f⟫_ℝ = 0) {α β : ℝ}
    (h : Complex.exp (2 * α * Complex.I) = -Complex.exp (2 * β * Complex.I)) : ⟪dir e f α, dir e f β⟫_ℝ = 0 := by
  rw [dir_inner he hf ef]
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  have ea : ∀ t : ℝ, Complex.exp (2 * t * Complex.I) = Complex.exp ((2 * t : ℝ) * Complex.I) := fun t => by push_cast; rfl
  rw [ea, ea, Complex.neg_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h1
  rw [ea, ea, Complex.neg_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at h2
  have h3 : Real.cos (2 * (β - α)) = -1 := by
    rw [show 2 * (β - α) = 2 * β - 2 * α by ring, Real.cos_sub, h1, h2]
    linear_combination -(Real.cos_sq_add_sin_sq (2 * β))
  rw [Real.cos_two_mul] at h3
  have : Real.cos (β - α) ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

/-- Every vector of the plane has an angle. -/
theorem exists_angle (e f : E) (s t : ℝ) : ∃ r α : ℝ, s • e + t • f = r • dir e f α := by
  refine ⟨‖(⟨s, t⟩ : ℂ)‖, (⟨s, t⟩ : ℂ).arg, ?_⟩
  have h1 := Complex.norm_mul_cos_arg (⟨s, t⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨s, t⟩ : ℂ)
  simp only at h1 h2
  rw [dir, smul_add, smul_smul, smul_smul, h1, h2]

end LoopSeries
