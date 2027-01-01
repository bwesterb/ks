import HoleLimits.Mean

/-!
# Turning the frame about the ray
-/

open MeasureTheory Finset TriangleRules FrameCover
open scoped InnerProductSpace ENNReal
namespace HoleLimits

/-- The rotation by `θ` about `h`. -/
noncomputable def rot (f g h : E) (θ : ℝ) (v : E) : E :=
  ⟪v, f⟫_ℝ • (Real.cos θ • f + Real.sin θ • g) + ⟪v, g⟫_ℝ • (-Real.sin θ • f + Real.cos θ • g) +
    ⟪v, h⟫_ℝ • h

theorem rot_iso {f g h : E} (on : Orthonormal ℝ ![f, g, h]) (θ : ℝ) :
    ∃ S : E ≃ₗᵢ[ℝ] E, LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∧ ∀ v, S v = rot f g h θ v := by
  have A : Axis h f g h := ⟨on, 1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨ff, gg, hh, fg, fh, gh⟩ := A.facts
  have gf : ⟪g, f⟫_ℝ = 0 := by rw [real_inner_comm]; exact fg
  have hf : ⟪h, f⟫_ℝ = 0 := by rw [real_inner_comm]; exact fh
  have hg : ⟪h, g⟫_ℝ = 0 := by rw [real_inner_comm]; exact gh
  have cs := Real.cos_sq_add_sin_sq θ
  have nf : ‖f‖ = 1 := by simpa using on.1 0
  have ng : ‖g‖ = 1 := by simpa using on.1 1
  have nh : ‖h‖ = 1 := by simpa using on.1 2
  have on' : Orthonormal ℝ ![Real.cos θ • f + Real.sin θ • g, -Real.sin θ • f + Real.cos θ • g, h] := by
    have d1 : ⟪Real.cos θ • f + Real.sin θ • g, Real.cos θ • f + Real.sin θ • g⟫_ℝ = 1 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ff,
        gg, fg, gf]; linarith
    have d2 : ⟪-Real.sin θ • f + Real.cos θ • g, -Real.sin θ • f + Real.cos θ • g⟫_ℝ = 1 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ff,
        gg, fg, gf]; linarith
    have n1 : ‖Real.cos θ • f + Real.sin θ • g‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at d1; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 d1
    have n2 : ‖-Real.sin θ • f + Real.cos θ • g‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at d2; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 d2
    refine ⟨fun i => by fin_cases i; exacts [n1, n2, nh], fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, nf, ng,
          nh, fg, fh, gh, gf, hf, hg]; try ring)
  have sp : ∀ {b : Fin 3 → E}, Orthonormal ℝ b → ⊤ ≤ Submodule.span ℝ (Set.range b) := fun hf =>
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let b1 := OrthonormalBasis.mk on (sp on)
  let b2 := OrthonormalBasis.mk on' (sp on')
  let S := b1.equiv b2 (Equiv.refl _)
  have hS : ∀ i, S (![f, g, h] i) =
      ![Real.cos θ • f + Real.sin θ • g, -Real.sin θ • f + Real.cos θ • g, h] i := by
    intro i
    have := b1.equiv_apply_basis b2 (Equiv.refl _) i
    simpa [S, b1, b2] using this
  have s0 : S f = Real.cos θ • f + Real.sin θ • g := hS 0
  have s1 : S g = -Real.sin θ • f + Real.cos θ • g := hS 1
  have s2 : S h = h := hS 2
  have ex : ∀ v : E, v = ⟪v, f⟫_ℝ • f + ⟪v, g⟫_ℝ • g + ⟪v, h⟫_ℝ • h := by
    intro v
    refine ext_inner_right ℝ fun w => ?_
    rw [A.expand v w]
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm f w, real_inner_comm g w, real_inner_comm h w]
  refine ⟨S, ?_, fun v => ?_⟩
  · rw [← LinearMap.det_toMatrix b1.toBasis, Matrix.det_fin_three]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    have b : ∀ i, b1 i = ![f, g, h] i := fun i => by simp [b1]
    simp only [b, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hS]
    simp [inner_add_right, real_inner_smul_right, nf, ng, nh, fg, fh, gh, gf, hf, hg]
    nlinarith
  · conv_lhs => rw [ex v]
    rw [map_add, map_add, map_smul, map_smul, map_smul, s0, s1, s2]; rfl

theorem inner_rot {f g h : E} (β θ : ℝ) (v : E) (on : Orthonormal ℝ ![f, g, h]) :
    ⟪pt f g β, rot f g h θ v⟫_ℝ = ⟪pt f g (β - θ), v⟫_ℝ := by
  have A : Axis h f g h := ⟨on, 1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨ff, gg, hh, fg, fh, gh⟩ := A.facts
  have gf : ⟪g, f⟫_ℝ = 0 := by rw [real_inner_comm]; exact fg
  unfold pt rot
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ff, gg,
    fg, fh, gh, gf, Real.cos_sub, Real.sin_sub, real_inner_comm v]
  ring

theorem inner_rot_axis {x f g h : E} (H : Axis x f g h) (θ : ℝ) (v : E) :
    ⟪x, rot f g h θ v⟫_ℝ = ⟪x, v⟫_ℝ := by
  obtain ⟨ff, gg, hh, fg, fh, gh⟩ := H.facts
  have hf : ⟪h, f⟫_ℝ = 0 := by rw [real_inner_comm]; exact fh
  have hg : ⟪h, g⟫_ℝ = 0 := by rw [real_inner_comm]; exact gh
  obtain ⟨k, hk, rfl⟩ := H.hx
  unfold rot
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, hh, hf, hg,
    real_inner_comm v]
  ring

/-- The frames in which one of the directions `β ∈ B` erases `x`. -/
def ErB (x f g : E) (B : Finset ℝ) : Set (Fin 3 → E) :=
  {e | ∃ β ∈ B, Beats (coo e (pt f g β)) (coo e x)}

theorem meas_ErB (x f g : E) (B : Finset ℝ) : MeasurableSet (ErB x f g B) := by
  have : ErB x f g B = ⋃ β ∈ B, {e | Beats (coo e (pt f g β)) (coo e x)} := by
    ext e; simp [ErB]
  rw [this]
  refine Finset.measurableSet_biUnion _ fun β _ => ?_
  have hm : Measurable fun e : Fin 3 → E => (coo e (pt f g β), coo e x) := by
    unfold coo; fun_prop
  exact hm meas_beats

/-- **The circle of starts** (062d §1): for one frame, turned about `x` by a uniform angle, the
chance to erase `x` is at most the sum over the gaps of `min (gap, L)/π`. -/
theorem turn_le {e : Fin 3 → E} (he : Orthonormal ℝ e) {x f g h : E} (H : Axis x f g h)
    (hG : Gen (coo e x)) (B : Finset ℝ) {gp : Cir → ℝ}
    (hg : ∀ φ ∈ B.image (fun β : ℝ => (β : Cir)), ∃ ψ ∈ B.image (fun β : ℝ => (β : Cir)), gp φ = rep (φ - ψ)) :
    volume {θ : ℝ | θ ∈ Set.Ioc 0 Real.pi ∧ (fun i => rot f g h θ (e i)) ∈ ErB x f g B} ≤
      ∑ φ ∈ B.image (fun β : ℝ => (β : Cir)), ENNReal.ofReal (min (gp φ) (ell (coo e x))) := by
  obtain ⟨α, hα⟩ := arc_angles he H hG
  set Φ := B.image (fun β : ℝ => (β : Cir)) with hΦ
  let S : Set Cir := ⋃ φ ∈ Φ, {t : Cir | ∃ s : ℝ, 0 ≤ s ∧ s ≤ min (ell (coo e x)) (gp φ) ∧ t = φ - α - s}
  have hsub : {θ : ℝ | θ ∈ Set.Ioc 0 Real.pi ∧ (fun i => rot f g h θ (e i)) ∈ ErB x f g B} ⊆
      ((fun θ : ℝ => (θ : Cir)) ⁻¹' toMeasurable volume S) ∩ Set.Ioc 0 (0 + Real.pi) := by
    rintro θ ⟨hθ, β, hβ, hb⟩
    refine ⟨subset_toMeasurable _ _ ?_, by rw [zero_add]; exact hθ⟩
    have e1 : coo (fun i => rot f g h θ (e i)) (pt f g β) = coo e (pt f g (β - θ)) := by
      ext i; exact inner_rot β θ (e i) H.on
    have e2 : coo (fun i => rot f g h θ (e i)) x = coo e x := by
      ext i; exact inner_rot_axis H θ (e i)
    rw [e1, e2] at hb
    obtain ⟨s, s0, s1, s2⟩ := hα _ hb
    obtain ⟨φ, hφ, t, t0, t1, t2⟩ := first hg (t := (θ : Cir)) (α := α) (l := ell (coo e x))
      (mem_image_of_mem _ hβ) s0 s1 (by
        rw [AddCircle.coe_sub] at s2
        have : (θ : Cir) = β - (β - θ) := by abel
        rw [this, s2]; abel)
    exact Set.mem_biUnion hφ ⟨t, t0, t1, t2⟩
  have hmp := AddCircle.measurePreserving_mk Real.pi 0
  calc _ ≤ volume (((fun θ : ℝ => (θ : Cir)) ⁻¹' toMeasurable volume S) ∩ Set.Ioc 0 (0 + Real.pi)) :=
        measure_mono hsub
    _ = volume (toMeasurable volume S) := by
        rw [← Measure.restrict_apply' measurableSet_Ioc]
        exact hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = volume S := measure_toMeasurable _
    _ ≤ ∑ φ ∈ Φ, volume {t : Cir | ∃ s : ℝ, 0 ≤ s ∧ s ≤ min (ell (coo e x)) (gp φ) ∧
          t = φ - α - s} := measure_biUnion_finset_le _ _
    _ ≤ _ := by
        refine sum_le_sum fun φ _ => ?_
        rw [min_comm]
        exact arc_volume _ _

end HoleLimits
