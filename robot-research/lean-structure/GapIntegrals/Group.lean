import IndependentHoles.Main
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A uniform frame is the image of Haar measure; turning it about its third axis
-/

open MeasureTheory Set TriangleRules FrameCover
open scoped InnerProductSpace ENNReal
namespace GapIntegrals

/-- Haar probability on the group of all isometries. -/
noncomputable def nu : Measure U3 := Measure.haarMeasure ⊤

instance : nu.IsHaarMeasure := inferInstanceAs (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts U3)).IsHaarMeasure
instance : IsProbabilityMeasure nu := ⟨by have := Measure.haarMeasure_self (G := U3) (K₀ := ⊤); simpa [nu] using this⟩
instance : nu.IsMulRightInvariant := ⟨fun g => by
  have hm : Measurable fun h : U3 => h * g := measurable_mul_const g
  have p : IsProbabilityMeasure (nu.map fun h => h * g) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h : (nu.map fun h => h * g).IsHaarMeasure := by
    have l : (nu.map fun h => h * g).IsMulLeftInvariant := ⟨fun k => by
      rw [Measure.map_map (measurable_const_mul k) hm]
      have : ((fun x => k * x) ∘ fun h => h * g) = (fun h => h * g) ∘ fun x => k * x := by funext x; simp [mul_assoc]
      rw [this, ← Measure.map_map hm (measurable_const_mul k), map_mul_left_eq_self]⟩
    exact Measure.isHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ (by simp) (by rw [measure_univ]; simp) (by rw [measure_univ]; simp)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- An isometry as a member of the group. -/
noncomputable def ofIso (R : E ≃ₗᵢ[ℝ] E) : U3 := Unitary.linearIsometryEquiv.symm R
theorem ofIso_apply (R : E ≃ₗᵢ[ℝ] E) (p : E) : (ofIso R : E →L[ℝ] E) p = R p := by
  conv_rhs => rw [show R = Unitary.linearIsometryEquiv (ofIso R) from (Unitary.linearIsometryEquiv.apply_symm_apply R).symm]
  rfl
theorem iso_apply (g : U3) (p : E) : Unitary.linearIsometryEquiv g p = (g : E →L[ℝ] E) p := rfl

theorem det_iso (S : E ≃ₗᵢ[ℝ] E) : LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∨ LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h := b.det_to_matrix_orthonormalBasis_real (b.map S)
  have e : b.toBasis.det (b.map S) = LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) := by
    have := b.toBasis.det_comp (S.toLinearEquiv : E →ₗ[ℝ] E) b
    have one : b.toBasis.det b = 1 := by have := b.toBasis.det_self; simpa using this
    rw [one, mul_one] at this; rw [← this]; congr 1
  rw [e] at h; exact h

/-- The frame `g e`. -/
noncomputable def mv (g : U3) (e : Fin 3 → E) : Fin 3 → E := fun i => (g : E →L[ℝ] E) (e i)

theorem mv_mul (g h : U3) (e : Fin 3 → E) : mv (g * h) e = mv g (mv h e) := rfl

theorem meas_mv : Measurable fun q : U3 × (Fin 3 → E) => mv q.1 q.2 := by
  refine measurable_pi_iff.2 fun i => Continuous.measurable ?_
  exact (continuous_subtype_val.comp continuous_fst).clm_apply ((continuous_apply i).comp continuous_snd)

theorem meas_mv_left (e : Fin 3 → E) : Measurable fun g : U3 => mv g e := meas_mv.comp (measurable_id.prodMk measurable_const)
theorem meas_mv_right (g : U3) : Measurable fun e : Fin 3 → E => mv g e := meas_mv.comp (measurable_const.prodMk measurable_id)

theorem on_mv (g : U3) {e : Fin 3 → E} (he : Orthonormal ℝ e) : Orthonormal ℝ (mv g e) :=
  he.comp_linearIsometryEquiv (Unitary.linearIsometryEquiv g)

/-- Every orthonormal frame is an image of another. -/
theorem ex_mv {e f : Fin 3 → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) : ∃ g : U3, mv g e = f := by
  have cs : ∀ {f : Fin 3 → E}, Orthonormal ℝ f → ⊤ ≤ Submodule.span ℝ (Set.range f) := fun hf =>
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let b1 := OrthonormalBasis.mk he (cs he)
  let b2 := OrthonormalBasis.mk hf (cs hf)
  refine ⟨ofIso (b1.equiv b2 (Equiv.refl _)), ?_⟩
  ext1 i
  rw [mv, ofIso_apply]
  have := b1.equiv_apply_basis b2 (Equiv.refl _) i
  simpa [b1, b2] using this

theorem nu_right {Ω : Set (Fin 3 → E)} (hΩ : MeasurableSet Ω) (g : U3) (e : Fin 3 → E) : nu {h | mv h (mv g e) ∈ Ω} = nu {h | mv h e ∈ Ω} := by
  have m : MeasurableSet {h | mv h e ∈ Ω} := meas_mv_left e hΩ
  conv_rhs => rw [← map_mul_right_eq_self nu g]
  rw [Measure.map_apply (measurable_mul_const g) m]; rfl

variable {μ : Measure (Fin 3 → E)}

/-- **A uniform frame is the image of Haar measure**, for events that do not change when all axes are reversed. -/
theorem haar_eq (h : Uniform μ) {Ω : Set (Fin 3 → E)} (hΩ : MeasurableSet Ω) (sgn : ∀ e, (fun i => -e i) ∈ Ω ↔ e ∈ Ω) :
    μ Ω = nu {g | mv g ax ∈ Ω} := by
  have := h.prob
  have hD : MeasurableSet {q : U3 × (Fin 3 → E) | mv q.1 q.2 ∈ Ω} := meas_mv hΩ
  have a := Measure.prod_apply (μ := nu) (ν := μ) hD
  have b := Measure.prod_apply_symm (μ := nu) (ν := μ) hD
  have inv : ∀ (S : E ≃ₗᵢ[ℝ] E), LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1 → μ {e | (fun i => S (e i)) ∈ Ω} = μ Ω := fun S hS => by
    have mm : Measurable fun (e : Fin 3 → E) i => S (e i) :=
      measurable_pi_iff.2 fun i => S.continuous.measurable.comp (measurable_pi_apply i)
    conv_rhs => rw [← h.invariant S hS]
    rw [Measure.map_apply mm hΩ]; rfl
  have a' : ∀ g : U3, μ (Prod.mk g ⁻¹' {q : U3 × (Fin 3 → E) | mv q.1 q.2 ∈ Ω}) = μ Ω := fun g => by
    let S := Unitary.linearIsometryEquiv g
    rcases det_iso S with d | d
    · exact inv S d
    · rw [← inv (S.trans (LinearIsometryEquiv.neg ℝ)) (by
        have : ((S.trans (LinearIsometryEquiv.neg ℝ)).toLinearEquiv : E →ₗ[ℝ] E) = (-1 : ℝ) • (S.toLinearEquiv : E →ₗ[ℝ] E) := by
          ext v; simp
        rw [this, LinearMap.det_smul, d]; norm_num)]
      congr 1; ext e
      exact (sgn (mv g e)).symm
  have b' : ∀ᵐ e ∂μ, nu ((fun g => (g, e)) ⁻¹' {q : U3 × (Fin 3 → E) | mv q.1 q.2 ∈ Ω}) = nu {g | mv g ax ∈ Ω} := by
    filter_upwards [h.orthonormal] with e he
    obtain ⟨g, rfl⟩ := ex_mv ax_on he
    exact nu_right hΩ g ax
  rw [a, lintegral_congr_ae b', lintegral_const, measure_univ, mul_one, lintegral_congr a', lintegral_const, measure_univ, mul_one] at b
  exact b

/-- The frame turned by `θ` about its third axis. -/
noncomputable def tu (θ : ℝ) (e : Fin 3 → E) : Fin 3 → E :=
  ![Real.cos θ • e 0 + Real.sin θ • e 1, -Real.sin θ • e 0 + Real.cos θ • e 1, e 2]

theorem tu_on (θ : ℝ) {e : Fin 3 → E} (he : Orthonormal ℝ e) : Orthonormal ℝ (tu θ e) := by
  have h : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 he
  have cs := Real.cos_sq_add_sin_sq θ
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tu, -inner_self_eq_norm_sq_to_K, -real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h, he.1] <;>
    first | linear_combination cs | ring | skip

theorem mv_tu (g : U3) (θ : ℝ) (e : Fin 3 → E) : mv g (tu θ e) = tu θ (mv g e) := by
  ext1 i; fin_cases i <;> simp [mv, tu]

theorem meas_tu : Measurable fun q : ℝ × (Fin 3 → E) => tu q.1 q.2 := by
  refine measurable_pi_iff.2 fun i => Continuous.measurable ?_
  fin_cases i <;> simp only [tu] <;> [show Continuous fun q : ℝ × (Fin 3 → E) => Real.cos q.1 • q.2 0 + Real.sin q.1 • q.2 1;
    show Continuous fun q : ℝ × (Fin 3 → E) => -Real.sin q.1 • q.2 0 + Real.cos q.1 • q.2 1; show Continuous fun q : ℝ × (Fin 3 → E) => q.2 2] <;> fun_prop

/-- **The spin**: the mean over the turned frames. -/
theorem spin {Ω : Set (Fin 3 → E)} (hΩ : MeasurableSet Ω) {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal T * nu {g | mv g ax ∈ Ω} = ∫⁻ g, volume ({θ | tu θ (mv g ax) ∈ Ω} ∩ Ioc 0 T) ∂nu := by
  have hD : MeasurableSet {q : U3 × ℝ | tu q.2 (mv q.1 ax) ∈ Ω} :=
    meas_tu.comp (measurable_snd.prodMk ((meas_mv_left ax).comp measurable_fst)) hΩ
  have a := Measure.prod_apply (μ := nu) (ν := volume.restrict (Ioc 0 T)) hD
  have b := Measure.prod_apply_symm (μ := nu) (ν := volume.restrict (Ioc 0 T)) hD
  have b' : ∀ θ, nu ((fun g => (g, θ)) ⁻¹' {q : U3 × ℝ | tu q.2 (mv q.1 ax) ∈ Ω}) = nu {g | mv g ax ∈ Ω} := fun θ => by
    obtain ⟨k, hk⟩ := ex_mv ax_on (tu_on θ ax_on)
    rw [← nu_right hΩ k ax, hk]
    congr 1; ext g; exact (by rw [mv_tu] : tu θ (mv g ax) ∈ Ω ↔ mv g (tu θ ax) ∈ Ω)
  rw [a, lintegral_congr b', lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at b
  rw [mul_comm, ← b]
  refine lintegral_congr fun g => ?_
  rw [Measure.restrict_apply' measurableSet_Ioc]; rfl

/-- The law of the third axis, in the coordinates of a fixed orthonormal frame `y`. -/
theorem third_axis {y : Fin 3 → E} (hy : Orthonormal ℝ y) {F : (Fin 3 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (fun i => |⟪y i, mv g ax 2⟫_ℝ|) ∂nu = ∫⁻ p, F (ab ax p) ∂((TenBases.ballMeasure univ)⁻¹ • TenBases.ballMeasure) := by
  let f : U3 → Fin 3 → E := fun g => mv g⁻¹ y
  have mf : Measurable f := (meas_mv_left y).comp measurable_inv
  have U : Uniform (nu.map f) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance, ?_, fun S _ => ?_⟩
    · refine (ae_map_iff mf.aemeasurable ?_).2 (Filter.Eventually.of_forall fun g => on_mv _ hy)
      have : {e : Fin 3 → E | Orthonormal ℝ e} = ⋂ i, ⋂ j, {e | inner ℝ (e i) (e j) = if i = j then (1:ℝ) else 0} := by
        ext e; simp only [Set.mem_iInter]; exact orthonormal_iff_ite
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => (isClosed_eq (by fun_prop) continuous_const).measurableSet
    · have mS : Measurable fun (e : Fin 3 → E) i => S (e i) :=
        measurable_pi_iff.2 fun i => S.continuous.measurable.comp (measurable_pi_apply i)
      rw [Measure.map_map mS mf]
      have e : (fun (e : Fin 3 → E) i => S (e i)) ∘ f = f ∘ fun g => g * (ofIso S)⁻¹ := by
        funext g i
        change S (mv g⁻¹ y i) = mv (g * (ofIso S)⁻¹)⁻¹ y i
        rw [mul_inv_rev, inv_inv, mv_mul]
        exact (ofIso_apply S _).symm
      rw [e, ← Measure.map_map mf (measurable_mul_const _), map_mul_right_eq_self]
  have a2 : ax 2 ≠ 0 := by have := ax_on.1 2; intro h; rw [h] at this; simp at this
  have L := HoleLimits.law U a2
  have e1 : ∀ g, F (fun i => |⟪y i, mv g ax 2⟫_ℝ|) = F (ab (f g) (ax 2)) := fun g => by
    congr 1; ext i
    unfold ab; rw [ax_on.1 2, div_one, real_inner_comm (f g i)]
    congr 1
    have := (Unitary.linearIsometryEquiv g).inner_map_map (f g i) (ax 2)
    rw [← this]
    congr 1
    change y i = mv g (mv g⁻¹ y) i
    rw [← mv_mul, mul_inv_cancel]; rfl
  rw [lintegral_congr e1]
  have m1 := HoleLimits.meas_ab1 (ax 2)
  have e2 : ∫⁻ g, F (ab (f g) (ax 2)) ∂nu = ∫⁻ c, F c ∂((nu.map f).map fun e => ab e (ax 2)) := by
    rw [lintegral_map hF m1]; exact (lintegral_map (hF.comp m1) mf).symm
  rw [e2, L, lintegral_smul_measure, lintegral_map hF HoleLimits.meas_ab2, lintegral_smul_measure]

end GapIntegrals
