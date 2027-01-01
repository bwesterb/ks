import HoleLimits.Turn

/-!
# The chance to erase a ray is at most the sum of `Q` over its gaps (062d §1)
-/

open MeasureTheory Finset TriangleRules FrameCover
open scoped InnerProductSpace ENNReal
namespace HoleLimits

theorem ball_finite : IsFiniteMeasure TenBases.ballMeasure :=
  ⟨by rw [TenBases.ballMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

theorem meas_ab1 (u : E) : Measurable fun e : Fin 3 → E => ab e u := by unfold ab; fun_prop
theorem meas_ab2 : Measurable fun p : E => ab ax p := by unfold ab; fun_prop

theorem coo_ax (p : E) : coo ax p = fun i => p i := by
  ext i; unfold coo ax; simp [EuclideanSpace.inner_single_right]

theorem ell_ab_ax (p : E) : ell (ab ax p) = ell fun i => p i := by
  by_cases hp : p = 0
  · subst hp; congr 1; ext i; simp [ab]
  · rw [ell_ab ax hp, coo_ax]

theorem gen_ab (e : Fin 3 → E) {u : E} (hu : u ≠ 0) : Gen (ab e u) ↔ Gen (coo e u) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h : ∀ i, ab e u i = |coo e u i| / ‖u‖ := fun i => rfl
  have h2 : ∀ i, |ab e u i| = |coo e u i| / ‖u‖ := fun i => by
    rw [h, abs_div, abs_abs, abs_of_pos hn]
  unfold Gen
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => forall_congr' fun j => ?_)
  · rw [h]; simp [hn.ne']
  · rw [h2, h2]; exact imp_congr_right fun _ => not_congr (div_left_inj' hn.ne')

theorem meas_gen : MeasurableSet {c : Fin 3 → ℝ | ¬Gen c} := by
  have : {c : Fin 3 → ℝ | ¬Gen c} = (⋃ i, {c | c i = 0}) ∪ ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {c | |c i| = |c j|} := by
    ext c; simp only [Gen, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]; push Not
    constructor
    · intro h
      by_cases h0 : ∀ i, c i ≠ 0
      · obtain ⟨i, j, h1, h2⟩ := h h0; exact Or.inr ⟨i, j, h1, h2⟩
      · push Not at h0; exact Or.inl h0
    · rintro (⟨i, hi⟩ | ⟨i, j, h1, h2⟩) h
      · exact absurd hi (h i)
      · exact ⟨i, j, h1, h2⟩
  rw [this]
  refine (MeasurableSet.iUnion fun i => measurableSet_eq_fun (by fun_prop) (by fun_prop)).union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_eq_fun (by fun_prop) (by fun_prop))

theorem plane_null {v : E} (hv : v ≠ 0) : volume {p : E | ⟪v, p⟫_ℝ = 0} = 0 := by
  have h : {p : E | ⟪v, p⟫_ℝ = 0} = ((ℝ ∙ v)ᗮ : Submodule ℝ E) := by
    ext p; simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [h]
  refine Measure.addHaar_submodule _ _ fun ht => hv ?_
  have : v ∈ (ℝ ∙ v)ᗮ := by rw [ht]; trivial
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 this)

theorem ae_gen : ∀ᵐ p ∂TenBases.ballMeasure, Gen fun i => p i := by
  unfold TenBases.ballMeasure
  refine ae_restrict_of_ae ?_
  have ia : ∀ (i : Fin 3) (p : E), ⟪ax i, p⟫_ℝ = p i := fun i p => by
    unfold ax; simp [EuclideanSpace.inner_single_left]
  have h1 : ∀ i : Fin 3, ∀ᵐ p : E, p i ≠ 0 := fun i => by
    have := plane_null (v := ax i) (by
      intro h; have := congrArg (fun p : E => p i) h; simp [ax] at this)
    rw [ae_iff]; simpa [ia] using this
  have h2 : ∀ i j : Fin 3, i ≠ j → ∀ᵐ p : E, |p i| ≠ |p j| := fun i j hij => by
    have a := plane_null (v := ax i - ax j) (by
      intro h; have := congrArg (fun p : E => p i) h; simp [ax, hij] at this)
    have b := plane_null (v := ax i + ax j) (by
      intro h; have := congrArg (fun p : E => p i) h; simp [ax, hij] at this)
    have a' : ∀ᵐ p : E, p i - p j ≠ 0 := by
      rw [ae_iff]; simpa [inner_sub_left, ia] using a
    have b' : ∀ᵐ p : E, p i + p j ≠ 0 := by
      rw [ae_iff]; simpa [inner_add_left, ia] using b
    filter_upwards [a', b'] with p pa pb h
    rcases abs_eq_abs.1 h with h | h
    · exact pa (by linarith)
    · exact pb (by linarith)
  have h3 : ∀ᵐ p : E, ∀ i, p i ≠ 0 := ae_all_iff.2 h1
  have h4 : ∀ᵐ p : E, ∀ i j, i ≠ j → |p i| ≠ |p j| := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun p h' => absurd h h'
    · filter_upwards [h2 i j h] with p hp _ using hp
  filter_upwards [h3, h4] with p a b using ⟨a, b⟩

variable {μ : Measure (Fin 3 → E)}

/-- The law of the coordinates of a fixed ray in a uniform frame. -/
theorem law (h : Uniform μ) {u : E} (hu : u ≠ 0) :
    μ.map (fun e => ab e u) =
      (TenBases.ballMeasure Set.univ)⁻¹ • TenBases.ballMeasure.map (fun p => ab ax p) := by
  have := h.prob
  have := ball_finite
  have m1 := meas_ab1 u
  have m2 := meas_ab2
  have b0 : TenBases.ballMeasure Set.univ ≠ 0 := by
    rw [TenBases.ballMeasure_univ]; simpa using StarBases.ball_pos
  ext C hC
  rw [Measure.map_apply m1 hC, Measure.smul_apply, Measure.map_apply m2 hC, smul_eq_mul]
  have := Uniform.prob_eq h hC hu
  unfold StarBases.sh at this
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 b0) (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_inv, TenBases.ballMeasure_univ, ENNReal.toReal_ofReal StarBases.ball_pos.le]
  unfold Measure.real at this
  exact this.trans (by rw [div_eq_inv_mul]; rfl)

theorem ae_gen_frame (h : Uniform μ) {u : E} (hu : u ≠ 0) : ∀ᵐ e ∂μ, Gen (coo e u) := by
  have m1 := meas_ab1 u
  have m2 := meas_ab2
  have h1 : μ {e | ab e u ∈ {c | ¬Gen c}} = 0 := by
    have := congrArg (fun ν => ν {c | ¬Gen c}) (law h hu)
    rw [Measure.map_apply m1 meas_gen, Measure.smul_apply, Measure.map_apply m2 meas_gen] at this
    have h0 : TenBases.ballMeasure ((fun p => ab ax p) ⁻¹' {c | ¬Gen c}) = 0 := by
      have g : ∀ᵐ p ∂TenBases.ballMeasure, Gen (ab ax p) := by
        filter_upwards [ae_gen] with p hp
        have : p ≠ 0 := by rintro rfl; exact hp.1 0 rfl
        rw [gen_ab ax this, coo_ax]; exact hp
      exact ae_iff.1 g
    rw [h0, smul_zero] at this; exact this
  rw [ae_iff]
  simpa [gen_ab _ hu] using h1

theorem int_min (a : ℝ) : Integrable (fun p : E => min a (ell fun i => p i)) TenBases.ballMeasure := by
  have := ball_finite
  have m : Measurable fun p : E => min a (ell fun i => p i) :=
    measurable_const.min (meas_ell.comp (by fun_prop))
  refine Integrable.of_bound m.aestronglyMeasurable (|a| + Real.pi) ?_
  filter_upwards [ae_gen] with p hp
  have h1 := ell_bounds fun i => p i
  have h2 := ell_nonneg hp
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · refine le_min ?_ ?_
    · linarith [neg_abs_le a, Real.pi_pos]
    · linarith [abs_nonneg a, Real.pi_pos]
  · exact (min_le_right _ _).trans (h1.trans (by linarith [abs_nonneg a]))

theorem Q_eq (a : ℝ) : Q a = (∫ p, min a (ell fun i => p i) ∂TenBases.ballMeasure) /
    (4 / 3 * Real.pi * Real.pi) := by
  unfold Q TenBases.ballMeasure
  congr 2
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

/-- The mean over the frames. -/
theorem mean_min (h : Uniform μ) {u : E} (hu : u ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ e, ENNReal.ofReal (min a (ell (coo e u))) ∂μ = ENNReal.ofReal (Real.pi * Q a) := by
  have m1 := meas_ab1 u
  have m2 := meas_ab2
  have mF : Measurable fun c : Fin 3 → ℝ => ENNReal.ofReal (min a (ell c)) :=
    (measurable_const.min meas_ell).ennreal_ofReal
  have e1 : ∫⁻ e, ENNReal.ofReal (min a (ell (coo e u))) ∂μ =
      ∫⁻ c, ENNReal.ofReal (min a (ell c)) ∂(μ.map fun e => ab e u) := by
    rw [lintegral_map mF m1]; simp only [ell_ab _ hu]
  rw [e1, law h hu, lintegral_smul_measure, lintegral_map mF m2, smul_eq_mul]
  simp only [ell_ab_ax]
  rw [← ofReal_integral_eq_lintegral_ofReal (int_min a), Q_eq, TenBases.ballMeasure_univ,
    ← ENNReal.ofReal_inv_of_pos StarBases.ball_pos, ← ENNReal.ofReal_mul (by positivity)]
  · congr 1; have := Real.pi_pos; field_simp
  · filter_upwards [ae_gen] with p hp using le_min ha (ell_nonneg hp)

/-- **The chance to erase `x`** when its neighbours are at the angles `B` is at most the sum of `Q`
over the gaps. -/
theorem erase_le (h : Uniform μ) {x f g k : E} (H : Axis x f g k) (B : Finset ℝ) {gp : Cir → ℝ}
    (hg : ∀ φ ∈ B.image (fun β : ℝ => (β : Cir)), 0 < gp φ ∧
      ∃ ψ ∈ B.image (fun β : ℝ => (β : Cir)), gp φ = rep (φ - ψ)) :
    μ (ErB x f g B) ≤ ∑ φ ∈ B.image (fun β : ℝ => (β : Cir)), ENNReal.ofReal (Q (gp φ)) := by
  have := h.prob
  have hx : x ≠ 0 := by
    obtain ⟨c, hc, rfl⟩ := H.hx
    have : k ≠ 0 := by rintro rfl; simpa using H.facts.2.2.1
    exact smul_ne_zero hc this
  have mE := meas_ErB x f g B
  have mR : Measurable fun z : (Fin 3 → E) × ℝ => fun i => rot f g k z.2 (z.1 i) := by
    unfold rot; fun_prop
  have hD : MeasurableSet {z : (Fin 3 → E) × ℝ | (fun i => rot f g k z.2 (z.1 i)) ∈ ErB x f g B} :=
    mR mE
  have a := Measure.prod_apply (μ := μ) (ν := volume.restrict (Set.Ioc 0 Real.pi)) hD
  have b := Measure.prod_apply_symm (μ := μ) (ν := volume.restrict (Set.Ioc 0 Real.pi)) hD
  have b' : ∫⁻ θ in Set.Ioc 0 Real.pi, μ ((fun e => (e, θ)) ⁻¹'
      {z : (Fin 3 → E) × ℝ | (fun i => rot f g k z.2 (z.1 i)) ∈ ErB x f g B}) =
      μ (ErB x f g B) * ENNReal.ofReal Real.pi := by
    have : ∀ θ : ℝ, μ ((fun e => (e, θ)) ⁻¹'
        {z : (Fin 3 → E) × ℝ | (fun i => rot f g k z.2 (z.1 i)) ∈ ErB x f g B}) = μ (ErB x f g B) := by
      intro θ
      obtain ⟨S, d, hS⟩ := rot_iso H.on θ
      have mm : Measurable fun (e : Fin 3 → E) i => S (e i) :=
        measurable_pi_iff.2 fun i => S.continuous.measurable.comp (measurable_pi_apply i)
      conv_rhs => rw [← h.invariant S d]
      rw [Measure.map_apply mm mE]
      simp only [hS]; rfl
    simp only [this]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have c : ∫⁻ e, volume.restrict (Set.Ioc 0 Real.pi) (Prod.mk e ⁻¹'
      {z : (Fin 3 → E) × ℝ | (fun i => rot f g k z.2 (z.1 i)) ∈ ErB x f g B}) ∂μ ≤
      ∫⁻ e, ∑ φ ∈ B.image (fun β : ℝ => (β : Cir)), ENNReal.ofReal (min (gp φ) (ell (coo e x))) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [h.orthonormal, ae_gen_frame h hx] with e he hG
    refine le_trans (le_of_eq ?_) (turn_le he H hG B fun φ hφ => (hg φ hφ).2)
    rw [Measure.restrict_apply' measurableSet_Ioc]
    congr 1; ext θ; exact and_comm
  have mc : ∀ φ : Cir, Measurable fun e : Fin 3 → E => ENNReal.ofReal (min (gp φ) (ell (coo e x))) :=
    fun φ => (measurable_const.min (meas_ell.comp (by unfold coo; fun_prop))).ennreal_ofReal
  rw [← a, b, b', lintegral_finsetSum _ fun φ _ => mc φ] at c
  have hpi : ENNReal.ofReal Real.pi ≠ 0 := by simpa using Real.pi_pos
  have d : ∑ φ ∈ B.image (fun β : ℝ => (β : Cir)), ∫⁻ e, ENNReal.ofReal (min (gp φ) (ell (coo e x))) ∂μ =
      (∑ φ ∈ B.image (fun β : ℝ => (β : Cir)), ENNReal.ofReal (Q (gp φ))) * ENNReal.ofReal Real.pi := by
    rw [sum_mul]
    refine sum_congr rfl fun φ hφ => ?_
    rw [mean_min h hx (hg φ hφ).1.le, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm]
  rw [d] at c
  exact (ENNReal.mul_le_mul_iff_left hpi ENNReal.ofReal_ne_top).1 c

end HoleLimits
