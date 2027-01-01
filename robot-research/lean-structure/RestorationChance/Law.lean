import RestorationChance.Region

/-! # Two rays of a uniform frame and two independent points of the ball

`law2`: the chance that the coordinates of two perpendicular unit vectors in a uniform frame satisfy a condition is the chance of the condition for the orthonormal pair made from two
independent points of the unit ball. -/

open TriangleRules FrameCover HoleLimits RestoredHoles MeasureTheory
open scoped InnerProductSpace ENNReal

namespace RestorationChance

/-- The pair of two points: the direction of the first, and the direction of the part of the second at a right angle to it. -/
noncomputable def px (z : E × E) : E := nz z.1
noncomputable def py (z : E × E) : E := nz (z.2 - ⟪nz z.1, z.2⟫_ℝ • nz z.1)

/-- The coordinates in the frame `e` as a vector. -/
noncomputable def co (e : Fin 3 → E) (y : E) : E := WithLp.toLp 2 (coo e y)

/-- Two independent points of the unit ball. -/
noncomputable def two : Measure (E × E) := TenBases.ballMeasure.prod TenBases.ballMeasure

theorem nz_map (S : E ≃ₗᵢ[ℝ] E) (v : E) : nz (S v) = S (nz v) := by unfold nz; rw [S.norm_map, map_smul]

theorem px_map (S : E ≃ₗᵢ[ℝ] E) (z : E × E) : px (S z.1, S z.2) = S (px z) := nz_map S _
theorem py_map (S : E ≃ₗᵢ[ℝ] E) (z : E × E) : py (S z.1, S z.2) = S (py z) := by
  unfold py; simp only; rw [nz_map, S.inner_map_map, ← map_smul, ← map_sub, nz_map]

theorem meas_nz : Measurable (nz : E → E) := by unfold nz; fun_prop
theorem meas_px : Measurable px := meas_nz.comp measurable_fst
theorem meas_py : Measurable py := by
  have h : Measurable fun z : E × E => ⟪nz z.1, z.2⟫_ℝ := Measurable.inner (𝕜 := ℝ) meas_px measurable_snd
  have k : Measurable fun z : E × E => nz z.1 := meas_px
  exact meas_nz.comp (measurable_snd.sub (h.smul k))

theorem co_iso {e : Fin 3 → E} (he : Orthonormal ℝ e) : ∃ S : E ≃ₗᵢ[ℝ] E, ∀ y, co e y = S y := by
  let b := OrthonormalBasis.mk he (he.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  refine ⟨b.repr, fun y => ?_⟩
  ext i
  rw [b.repr_apply_apply]
  simp [co, coo, b, real_inner_comm]

theorem co_map (S : E ≃ₗᵢ[ℝ] E) (e : Fin 3 → E) (y : E) : co (fun i => S (e i)) (S y) = co e y := by
  unfold co coo; simp only [S.inner_map_map]

theorem meas_co : Measurable fun z : (Fin 3 → E) × E => co z.1 z.2 := by
  have : Continuous fun z : (Fin 3 → E) × E => co z.1 z.2 := by unfold co coo; fun_prop
  exact this.measurable

/-- A rotation that takes the first two axes to a given orthonormal pair. -/
theorem ex_rot2 {X Y : E} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (o : ⟪X, Y⟫_ℝ = 0) :
    ∃ S : E ≃ₗᵢ[ℝ] E, LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∧ S (ax 0) = X ∧ S (ax 1) = Y := by
  have on2 : Orthonormal ℝ ![X, Y] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [hX, hY, o, real_inner_comm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E) (ι := Fin 3) (by simp) (v := ![X, Y, 0]) (s := {0, 1}) (by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [Set.restrict, hX, hY, o, real_inner_comm, Subtype.ext_iff])
  let a := OrthonormalBasis.mk ax_on (ax_on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let S := a.equiv b (Equiv.refl _)
  have hS : ∀ i, S (ax i) = b i := fun i => by
    have := a.equiv_apply_basis b (Equiv.refl _) i
    simpa [a] using this
  have s0 : S (ax 0) = X := by rw [hS, hb 0 (by simp)]; rfl
  have s1 : S (ax 1) = Y := by rw [hS, hb 1 (by simp)]; rfl
  let R := Submodule.reflection (ℝ ∙ (ax 2))ᗮ
  have axo : ∀ i j : Fin 3, i ≠ j → ⟪(ax i : E), ax j⟫_ℝ = 0 := fun i j h => ax_on.2 h
  have r0 : R (ax 0) = ax 0 := Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (axo 2 0 (by decide)))
  have r1 : R (ax 1) = ax 1 := Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (axo 2 1 (by decide)))
  have dR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
    have n2 : (ax 2 : E) ≠ 0 := fun k => by have := ax_on.1 2; rw [k] at this; simp at this
    have := (ℝ ∙ (ax 2 : E))ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton n2, pow_one] at this
    exact this
  have dS : LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∨ LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
    have m := S.measurePreserving.map_eq
    have k := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) (f := (S.toLinearEquiv : E →ₗ[ℝ] E)) (LinearEquiv.isUnit_det' _).ne_zero
    have m' : Measure.map (S.toLinearEquiv : E →ₗ[ℝ] E) (volume : Measure E) = volume := m
    rw [m'] at k
    have b1 := congrArg (fun ν : Measure E => ν (Metric.ball 0 1)) k
    simp only [Measure.smul_apply, smul_eq_mul] at b1
    have f : (volume : Measure E) (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
    have n : (volume : Measure E) (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
    have one : ENNReal.ofReal |(LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E))⁻¹| = 1 := by
      have : 1 * (volume : Measure E) (Metric.ball 0 1) = ENNReal.ofReal |(LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E))⁻¹| * (volume : Measure E) (Metric.ball 0 1) := by rw [one_mul]; exact b1
      exact ((ENNReal.mul_left_inj n f).1 this).symm
    rw [ENNReal.ofReal_eq_one, abs_inv, inv_eq_one] at one
    exact eq_or_eq_neg_of_abs_eq one
  rcases dS with d | d
  · exact ⟨S, d, s0, s1⟩
  · refine ⟨R.trans S, ?_, by show S (R _) = X; rw [r0, s0], by show S (R _) = Y; rw [r1, s1]⟩
    have e : ((R.trans S).toLinearEquiv : E →ₗ[ℝ] E) = (S.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ (R.toLinearEquiv : E →ₗ[ℝ] E) := rfl
    rw [e, LinearMap.det_comp, d, dR]; norm_num

/-- The pair measure is invariant under an isometry of both points. -/
theorem two_map (S : E ≃ₗᵢ[ℝ] E) {K : Set (E × E)} (mK : MeasurableSet K) : two {z | (S z.1, S z.2) ∈ K} = two K := by
  have p : MeasurePreserving S TenBases.ballMeasure TenBases.ballMeasure := ⟨S.continuous.measurable, by
    ext X hX
    rw [Measure.map_apply S.continuous.measurable hX]; exact ball_isometry S X⟩
  have := ball_finite
  exact (p.prod p).measure_preimage mK.nullMeasurableSet

/-- **Two rays.**  `D` is a condition on the frame that no rotation changes, `T` a change of the frame that commutes with rotations. -/
theorem law2 {μ : Measure (Fin 3 → E)} (h : Uniform μ) {D : Set (Fin 3 → E)} (mD : MeasurableSet D)
    (hD : ∀ S : E ≃ₗᵢ[ℝ] E, LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1 → ∀ e, (fun i => S (e i)) ∈ D ↔ e ∈ D)
    {T : (Fin 3 → E) → Fin 3 → E} (mT : Measurable T) (oT : ∀ e, Orthonormal ℝ e → Orthonormal ℝ (T e)) (cT : ∀ (S : E ≃ₗᵢ[ℝ] E) e, T (fun i => S (e i)) = fun i => S (T e i))
    {C : Set (E × E)} (mC : MeasurableSet C) (oC : ∀ z ∈ C, ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 ∧ ⟪z.1, z.2⟫_ℝ = 0) :
    μ D * two {z | (px z, py z) ∈ C} ≤ μ {e | e ∈ D ∧ (co (T e) (ax 0), co (T e) (ax 1)) ∈ C} * two Set.univ := by
  have := h.prob
  have := ball_finite
  have : IsFiniteMeasure two := by unfold two; infer_instance
  let G : Set ((Fin 3 → E) × (E × E)) := {w | w.1 ∈ D ∧ (co (T w.1) (px w.2), co (T w.1) (py w.2)) ∈ C}
  have mG : MeasurableSet G := by
    refine (measurable_fst mD).inter ?_
    have m1 : Measurable fun w : (Fin 3 → E) × (E × E) => (co (T w.1) (px w.2), co (T w.1) (py w.2)) :=
      (meas_co.comp ((mT.comp measurable_fst).prodMk (meas_px.comp measurable_snd))).prodMk (meas_co.comp ((mT.comp measurable_fst).prodMk (meas_py.comp measurable_snd)))
    exact m1 mC
  have mK : MeasurableSet {z : E × E | (px z, py z) ∈ C} := (meas_px.prodMk meas_py) mC
  have mm : ∀ X Y : E, MeasurableSet {e | e ∈ D ∧ (co (T e) X, co (T e) Y) ∈ C} := fun X Y => by
    refine mD.inter ?_
    exact ((meas_co.comp (mT.prodMk measurable_const)).prodMk (meas_co.comp (mT.prodMk measurable_const))) mC
  have a := Measure.prod_apply (μ := μ) (ν := two) mG
  have b := Measure.prod_apply_symm (μ := μ) (ν := two) mG
  have a' : μ D * two {z | (px z, py z) ∈ C} = ∫⁻ e, two (Prod.mk e ⁻¹' G) ∂μ := by
    have : ∫⁻ e, two (Prod.mk e ⁻¹' G) ∂μ = ∫⁻ e, D.indicator (fun _ => two {z | (px z, py z) ∈ C}) e ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [h.orthonormal] with e he
      by_cases eD : e ∈ D
      · obtain ⟨S, hS⟩ := co_iso (oT e he)
        rw [Set.indicator_of_mem eD, ← two_map S mK]
        congr 1; ext z
        show (e ∈ D ∧ (co (T e) (px z), co (T e) (py z)) ∈ C) ↔ (px (S z.1, S z.2), py (S z.1, S z.2)) ∈ C
        rw [hS, hS, px_map, py_map]; exact and_iff_right eD
      · rw [Set.indicator_of_notMem eD]
        have : Prod.mk e ⁻¹' G = ∅ := by ext z; simp [G, eD]
        rw [this, measure_empty]
    rw [this, lintegral_indicator mD, setLIntegral_const, mul_comm]
  rw [a', ← a, b, ← lintegral_const]
  refine lintegral_mono fun z => ?_
  show μ {e | e ∈ D ∧ (co (T e) (px z), co (T e) (py z)) ∈ C} ≤ _
  by_cases o : ‖px z‖ = 1 ∧ ‖py z‖ = 1 ∧ ⟪px z, py z⟫_ℝ = 0
  · obtain ⟨S, d, s0, s1⟩ := ex_rot2 o.1 o.2.1 o.2.2
    have mS : Measurable fun (e : Fin 3 → E) i => S (e i) := measurable_pi_iff.2 fun i => S.continuous.measurable.comp (measurable_pi_apply i)
    conv_lhs => rw [← h.invariant S d]
    rw [Measure.map_apply mS (mm _ _)]
    refine le_of_eq (congrArg μ (Set.ext fun e => ?_))
    show ((fun i => S (e i)) ∈ D ∧ (co (T fun i => S (e i)) (px z), co (T fun i => S (e i)) (py z)) ∈ C) ↔ _
    rw [hD S d, cT, ← s0, ← s1, co_map, co_map]; rfl
  · refine le_trans (le_of_eq ?_) bot_le
    have ae : ∀ᵐ e ∂μ, ¬(e ∈ D ∧ (co (T e) (px z), co (T e) (py z)) ∈ C) := by
      filter_upwards [h.orthonormal] with e he k
      obtain ⟨S, hS⟩ := co_iso (oT e he)
      have := oC _ k.2
      simp only [hS, S.norm_map, S.inner_map_map] at this
      exact o this
    simpa using ae_iff.1 ae

end RestorationChance
