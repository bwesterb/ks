import FrameCover.Single

/-! # Random frames: volumes and the two covering inequalities of 062, section 4 -/

open MeasureTheory
open scoped InnerProductSpace ENNReal
open TriangleRules

namespace FrameCover

/-! ### Averages -/

/-- A pointwise lower bound for a weighted count gives a lower bound for the weighted sum of the probabilities. -/
lemma average {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι) (w : ι → ℝ) (S : ι → Set Ω)
    (mS : ∀ i ∈ s, MeasurableSet (S i)) (k : ℝ) (h : ∀ᵐ ω ∂μ, k ≤ ∑ i ∈ s, w i * (S i).indicator (fun _ => 1) ω) :
    k ≤ ∑ i ∈ s, w i * μ.real (S i) := by
  have int : ∀ i ∈ s, Integrable (fun ω => w i * (S i).indicator (fun _ => (1:ℝ)) ω) μ := fun i hi =>
    ((integrable_const (1:ℝ)).indicator (mS i hi)).const_mul _
  have := integral_mono_ae (integrable_const k) (integrable_finset_sum s int) h
  rw [integral_const, probReal_univ, one_smul, integral_finset_sum s int] at this
  refine this.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
  rw [integral_const_mul]
  congr 1
  exact integral_indicator_one (mS i hi)

/-! ### Measurability -/

lemma measurable_ab : Measurable fun q : (Fin 3 → E) × E => ab q.1 q.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold ab
  have h1 : Measurable fun q : (Fin 3 → E) × E => ⟪q.2, q.1 i⟫_ℝ := by
    have : Continuous fun q : (Fin 3 → E) × E => ⟪q.2, q.1 i⟫_ℝ := by fun_prop
    exact this.measurable
  exact (h1.abs).div (measurable_snd.norm)

lemma measurableSet_Gp : MeasurableSet {c : Fin 3 → ℝ | Gp c} := by
  unfold Gp
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const

lemma measurable_side (i : Fin 3) : Measurable fun c : Fin 3 → ℝ => 2 * c i + √((1 - 2 * c (i + 1) ^ 2) * (1 - 2 * c (i + 2) ^ 2)) := by
  fun_prop

lemma measurableSet_One (i : Fin 3) : MeasurableSet {c : Fin 3 → ℝ | One c i} := measurableSet_lt measurable_const (measurable_side i)
lemma measurableSet_OneW (i : Fin 3) : MeasurableSet {c : Fin 3 → ℝ | OneW c i} := measurableSet_le measurable_const (measurable_side i)

/-- Gaps with all three inequalities. -/
def Good (c : Fin 3 → ℝ) : Prop := Gp c ∧ ∀ i, One c i

lemma measurableSet_Good : MeasurableSet {c : Fin 3 → ℝ | Good c} := by
  have : {c : Fin 3 → ℝ | Good c} = {c | Gp c} ∩ ⋂ i, {c | One c i} := by ext c; simp [Good]
  rw [this]; exact measurableSet_Gp.inter (MeasurableSet.iInter measurableSet_One)

/-! ### Rotations -/

/-- A rotation that takes the unit vector `u` to `-w`. -/
lemma ex_rot {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (n : u ≠ w) :
    ∃ S : E ≃ₗᵢ[ℝ] E, LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∧ S u = -w := by
  let R := Submodule.reflection (ℝ ∙ (u - w))ᗮ
  refine ⟨R.trans (LinearIsometryEquiv.neg ℝ), ?_, ?_⟩
  · have d : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
      have := (ℝ ∙ (u - w))ᗮ.det_reflection
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (sub_ne_zero.2 n), pow_one] at this
      exact this
    have e : ((R.trans (LinearIsometryEquiv.neg ℝ)).toLinearEquiv : E →ₗ[ℝ] E) = (-1 : ℝ) • (R.toLinearEquiv : E →ₗ[ℝ] E) := by
      ext v i; simp
    rw [e, LinearMap.det_smul, d]; simp; norm_num
  · have : R u = w := Submodule.reflection_sub (hu.trans hw.symm)
    show -(R u) = -w
    rw [this]

lemma ab_map (S : E ≃ₗᵢ[ℝ] E) (e : Fin 3 → E) (u : E) : ab (fun i => S (e i)) (S u) = ab e u := by
  ext i; unfold ab; rw [S.inner_map_map, S.norm_map]

lemma ab_smul (e : Fin 3 → E) (u : E) {s : ℝ} (hs : s ≠ 0) : ab e (s • u) = ab e u := by
  ext i; unfold ab
  rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.2 hs)]

lemma ab_nz' (e : Fin 3 → E) {u : E} (h : u ≠ 0) : ab e (nz u) = ab e u := ab_smul e u (inv_ne_zero (norm_ne_zero_iff.2 h))
lemma ab_neg (e : Fin 3 → E) (u : E) : ab e (-u) = ab e u := by rw [← neg_one_smul ℝ u]; exact ab_smul e u (by norm_num)

lemma ax_on : Orthonormal ℝ ax := by
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  convert this using 1
  ext i; simp [ax]

lemma ball_isometry (S : E ≃ₗᵢ[ℝ] E) (X : Set E) : TenBases.ballMeasure (S ⁻¹' X) = TenBases.ballMeasure X := by
  unfold TenBases.ballMeasure
  rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet, Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
  have : S ⁻¹' X ∩ Metric.ball 0 1 = S ⁻¹' (X ∩ Metric.ball 0 1) := by ext p; simp
  rw [this]
  exact S.measurePreserving.measure_preimage_equiv (f := S.toHomeomorph.toMeasurableEquiv) _

/-- The share of the sphere given by a condition on the coordinates is the same for all orthonormal frames. -/
lemma ball_frame {e : Fin 3 → E} (he : Orthonormal ℝ e) (C : Set (Fin 3 → ℝ)) :
    TenBases.ballMeasure {p | ab e p ∈ C} = TenBases.ballMeasure {p | ab ax p ∈ C} := by
  have cs : ∀ {f : Fin 3 → E}, Orthonormal ℝ f → ⊤ ≤ Submodule.span ℝ (Set.range f) := fun hf =>
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let b1 := OrthonormalBasis.mk he (cs he)
  let b2 := OrthonormalBasis.mk ax_on (cs ax_on)
  let S := b1.equiv b2 (Equiv.refl _)
  have hS : ∀ i, S (e i) = ax i := by
    intro i
    have := b1.equiv_apply_basis b2 (Equiv.refl _) i
    simpa [b1, b2] using this
  rw [← ball_isometry S {p | ab ax p ∈ C}]
  congr 1; ext p
  show ab e p ∈ C ↔ ab ax (S p) ∈ C
  rw [← ab_map S e p, show (fun i => S (e i)) = ax from funext hS]

namespace Uniform
variable {μ : Measure (Fin 3 → E)}

lemma mset {C : Set (Fin 3 → ℝ)} (hC : MeasurableSet C) (u : E) : MeasurableSet {e : Fin 3 → E | ab e u ∈ C} :=
  (measurable_ab.comp (measurable_id.prodMk measurable_const)) hC

lemma same (h : Uniform μ) {C : Set (Fin 3 → ℝ)} (hC : MeasurableSet C) {u w : E} (hu : u ≠ 0) (hw : w ≠ 0) :
    μ {e | ab e u ∈ C} = μ {e | ab e w ∈ C} := by
  by_cases n : nz u = nz w
  · simp only [← ab_nz' _ hu, ← ab_nz' _ hw, n]
  obtain ⟨S, d, hS⟩ := ex_rot (nz_norm hu) (nz_norm hw) n
  have mm : Measurable fun (e : Fin 3 → E) i => S (e i) :=
    measurable_pi_iff.2 fun i => S.continuous.measurable.comp (measurable_pi_apply i)
  conv_rhs => rw [← h.invariant S d]
  rw [Measure.map_apply mm (mset hC w)]
  congr 1; ext e
  show ab e u ∈ C ↔ ab (fun i => S (e i)) w ∈ C
  rw [← ab_nz' _ hu, ← ab_nz' _ hw, ← ab_neg _ (nz w), ← hS, ab_map]

/-- **Volumes.**  For a rotation-invariant random frame and a fixed ray, the probability of any (measurable) condition on the absolute
coordinates is the share of the sphere on which the condition holds in the fixed frame `ax`. -/
theorem prob_eq (h : Uniform μ) {C : Set (Fin 3 → ℝ)} (hC : MeasurableSet C) {u : E} (hu : u ≠ 0) :
    μ.real {e | ab e u ∈ C} = StarBases.sh {p | ab ax p ∈ C} := by
  have := h.prob
  have fin : IsFiniteMeasure TenBases.ballMeasure := ⟨by rw [TenBases.ballMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
  have hD : MeasurableSet {q : (Fin 3 → E) × E | ab q.1 q.2 ∈ C} := measurable_ab hC
  have a := Measure.prod_apply (μ := μ) (ν := TenBases.ballMeasure) hD
  have b := Measure.prod_apply_symm (μ := μ) (ν := TenBases.ballMeasure) hD
  have n0 : ∀ᵐ p ∂TenBases.ballMeasure, p ≠ 0 := by
    unfold TenBases.ballMeasure
    exact ae_restrict_of_ae (Measure.ae_ne volume 0)
  have b' : ∫⁻ p, μ ((fun e => (e, p)) ⁻¹' {q : (Fin 3 → E) × E | ab q.1 q.2 ∈ C}) ∂TenBases.ballMeasure =
      μ {e | ab e u ∈ C} * TenBases.ballMeasure Set.univ := by
    rw [← lintegral_const]
    refine lintegral_congr_ae ?_
    filter_upwards [n0] with p hp
    exact h.same hC hp hu
  have a' : ∫⁻ e, TenBases.ballMeasure (Prod.mk e ⁻¹' {q : (Fin 3 → E) × E | ab q.1 q.2 ∈ C}) ∂μ =
      TenBases.ballMeasure {p | ab ax p ∈ C} := by
    have : ∫⁻ e, TenBases.ballMeasure (Prod.mk e ⁻¹' {q : (Fin 3 → E) × E | ab q.1 q.2 ∈ C}) ∂μ =
        ∫⁻ _, TenBases.ballMeasure {p | ab ax p ∈ C} ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [h.orthonormal] with e he
      exact ball_frame he C
    rw [this, lintegral_const, measure_univ, mul_one]
  have k := (b'.symm.trans (b.symm.trans (a.trans a')))
  unfold StarBases.sh Measure.real
  rw [← k, ENNReal.toReal_mul, TenBases.ballMeasure_univ, ENNReal.toReal_ofReal StarBases.ball_pos.le,
    mul_div_assoc, div_self StarBases.ball_pos.ne', mul_one]

end Uniform

/-! ### The number `g` -/

lemma sh_null {X : Set E} (h : StarBases.sh X ≤ 0) : TenBases.ballMeasure X = 0 := by
  have fin : IsFiniteMeasure TenBases.ballMeasure := ⟨by rw [TenBases.ballMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
  have : StarBases.sh X = 0 := le_antisymm h (StarBases.sh_nonneg X)
  unfold StarBases.sh at this
  rcases div_eq_zero_iff.1 this with q | q
  · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 q
  · exact absurd q StarBases.ball_pos.ne'

/-- The circle at 45 degrees from an axis is a null set. -/
lemma circle_null {a : E} (ha : ‖a‖ = 1) : TenBases.ballMeasure {p | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} = 0 := by
  have z : TenBases.ballMeasure {(0:E)} = 0 := by
    unfold TenBases.ballMeasure; exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton _).le) zero_le
  have m : ∀ t : ℝ, MeasurableSet {p : E | t * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := fun t =>
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  refine sh_null (le_of_forall_pos_le_add fun ε hε => ?_)
  let s := √(1 / 2 : ℝ)
  have s0 : 0 < s := by positivity
  have ss : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have s1 : s < 1 := by nlinarith
  let q := max (s - ε) (s / 2)
  have q0 : 0 < q := lt_max_of_lt_right (by linarith)
  have q1 : q < s := max_lt (by linarith) (by linarith)
  have c1 := StarBases.sh_cone (q ^ 2) (by positivity) (by nlinarith) a ha
  have c2 := StarBases.sh_cone (1 / 2) (by norm_num) (by norm_num) a ha
  rw [Real.sqrt_sq q0.le] at c1
  have u := StarBases.sh_union (A := {p : E | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} \ {0}) (B := {p : E | 1 / 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2})
    (Set.disjoint_left.2 fun p h1 h2 => (ne_of_gt h2) h1.1) (m _)
  have sub : ({p : E | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} \ {0}) ∪ {p : E | 1 / 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2} ⊆
      {p : E | q ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
    have qq : q ^ 2 < 1 / 2 := by rw [← ss]; nlinarith
    rintro p (⟨h1, h2⟩ | h1)
    · have : 0 < ‖p‖ := norm_pos_iff.2 h2
      have h1 : ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2 := h1
      show q ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2
      rw [h1]; have : 0 < ‖p‖ ^ 2 := by positivity
      nlinarith
    · have h1 : 1 / 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2 := h1
      show q ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2
      nlinarith [sq_nonneg ‖p‖]
  have v := StarBases.sh_mono sub
  rw [u, c1, c2] at v
  have w : StarBases.sh {p : E | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} ≤ StarBases.sh ({p : E | ⟪p, a⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2} \ {0}) := by
    unfold StarBases.sh Measure.real
    rw [measure_diff_null z]
  have : s - ε ≤ q := le_max_left _ _
  show _ ≤ 0 + ε
  linarith

/-- **`g`**: the directions that are gaps for the coordinate axes take the share `3/√2 - 2`. -/
theorem sh_Gp : StarBases.sh {p : E | Gp (ab ax p)} = StarBases.g := by
  have a := ax_on
  have n0 : ∀ i, ax i ≠ 0 := fun i h => by have := a.1 i; rw [h] at this; simp at this
  rw [← StarBases.sh_gap (n0 0) (n0 1) (n0 2) (a.2 (by decide)) (a.2 (by decide)) (a.2 (by decide))]
  unfold StarBases.sh Measure.real
  congr 2
  have n : ∀ᵐ p ∂TenBases.ballMeasure, p ≠ 0 ∧ ∀ i, ⟪p, ax i⟫_ℝ ^ 2 ≠ 1 / 2 * ‖p‖ ^ 2 := by
    rw [Filter.eventually_and, ae_all_iff]
    constructor
    · unfold TenBases.ballMeasure; exact ae_restrict_of_ae (Measure.ae_ne volume 0)
    · intro i; rw [ae_iff]; simpa using circle_null (a.1 i)
  refine measure_congr ?_
  filter_upwards [n] with p ⟨p0, hp⟩
  have np : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 p0; positivity
  have k : ∀ i, ab ax p i ^ 2 < 1 / 2 ↔ ¬StarBases.Near p (ax i) := fun i => by
    rw [StarBases.near_unit (a.1 i), ab_sq, div_lt_iff₀ np, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hp i)⟩
  show Gp (ab ax p) = (¬_ ∧ ¬_ ∧ ¬_)
  unfold Gp
  simp only [k, Fin.forall_fin_succ, eq_iff_iff]
  simp

/-- `b` is part of `g`. -/
theorem b_le_g : b ≤ StarBases.g := by
  rw [← sh_Gp]; exact StarBases.sh_mono fun p h => h.1

namespace Uniform
variable {μ : Measure (Fin 3 → E)}

/-- **062, item 3, first half**: a fixed ray is a gap with probability `g = 3/√2 - 2`. -/
theorem prob_gap (h : Uniform μ) {u : E} (hu : u ≠ 0) : μ.real {e | Gp (ab e u)} = StarBases.g := by
  rw [← sh_Gp]; exact h.prob_eq measurableSet_Gp hu

/-- A fixed ray is a gap with all three inequalities (1) with probability `b`. -/
theorem prob_good (h : Uniform μ) {u : E} (hu : u ≠ 0) : μ.real {e | Gp (ab e u) ∧ ∀ i, One (ab e u) i} = b :=
  h.prob_eq measurableSet_Good hu

/-- Almost every frame is generic. -/
theorem generic {V : Type} {x : V → E} {T : Finset (Finset V)} (h : Uniform μ) (h0 : ∀ v, x v ≠ 0) : ∀ᵐ e ∂μ, Generic x T e := by
  have := h.prob
  unfold Generic
  refine (Filter.eventually_all_finset (rays T)).2 fun v _ => ?_
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have mC : MeasurableSet {c : Fin 3 → ℝ | c i ^ 2 = 1 / 2} := measurableSet_eq_fun (by fun_prop) measurable_const
  have k := h.prob_eq mC (h0 v)
  have z : TenBases.ballMeasure {p | ab ax p ∈ {c : Fin 3 → ℝ | c i ^ 2 = 1 / 2}} = 0 := by
    refine measure_mono_null (fun p hp => ?_) (circle_null (ax_on.1 i))
    have hp : ab ax p i ^ 2 = 1 / 2 := hp
    rw [ab_sq] at hp
    have : ‖p‖ ^ 2 ≠ 0 := fun q => by rw [q] at hp; norm_num at hp
    show ⟪p, ax i⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2
    rw [div_eq_iff this] at hp; exact hp
  unfold StarBases.sh at k
  rw [Measure.real, Measure.real, z] at k
  simp only [ENNReal.toReal_zero, zero_div] at k
  have := (ENNReal.toReal_eq_zero_iff _).1 k
  simpa using this.resolve_right (measure_ne_top _ _)

end Uniform

/-! ### Pointwise -/

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {e : Fin 3 → E}
open Classical

/-- Both weighted counts at one generic frame. -/
theorem pointwise (hU : Islands.Uncolourable x T) (he : Orthonormal ℝ e) (hg : Generic x T e) :
    2 ≤ ((rays T).filter fun v => Gp (ab e (x v))).card + ((wide x T).filter fun v => Good (ab e (x v))).card ∧
    3 ≤ ∑ v ∈ (rays T).filter (fun v => Gp (ab e (x v))), min 2 (r T v) + ((wide x T).filter fun v => Good (ab e (x v))).card := by
  have L := lab_of hU he (sel0_ok (T := T) hU he)
  have ge : gaps T (lb x (sel0 x T e) e) = (rays T).filter fun v => Gp (ab e (x v)) :=
    Finset.filter_congr fun v hv => lb0_none hg hv
  rw [← ge]
  by_cases h2 : 2 ≤ (gaps T (lb x (sel0 x T e) e)).card
  · exact ⟨by omega, by have := L.two h2; omega⟩
  have h1 : (gaps T (lb x (sel0 x T e) e)).card = 1 := by have := Finset.card_pos.2 L.gaps_ne; omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
  have mv := Finset.mem_filter.1 ((ge ▸ hv) ▸ Finset.mem_singleton_self v : v ∈ (rays T).filter fun v => Gp (ab e (x v)))
  obtain ⟨r3, o, s, -⟩ := single_gap hU he hg (v := v) fun u hu gu => by
    have : u ∈ gaps T (lb x (sel0 x T e) e) := by rw [ge]; exact Finset.mem_filter.2 ⟨hu, gu⟩
    rwa [hv, Finset.mem_singleton] at this
  have : 0 < ((wide x T).filter fun v => Good (ab e (x v))).card :=
    Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mv.1, r3, s⟩, mv.2, o⟩⟩
  rw [hv, Finset.card_singleton, Finset.sum_singleton, min_eq_left (by omega)]
  omega

/-- **062, section 4: the two covering inequalities.** -/
theorem covering (hU : Islands.Uncolourable x T) {μ : Measure (Fin 3 → E)} (h : Uniform μ) :
    2 ≤ StarBases.g * (rays T).card + b * (wide x T).card ∧
    3 ≤ StarBases.g * ((rays T).card + (shared T).card) + b * (wide x T).card := by
  have := h.prob
  have key : ∀ (w : V → ℝ) (k : ℝ), (∀ᵐ e ∂μ, k ≤ ∑ v ∈ (rays T).filter (fun v => Gp (ab e (x v))), w v +
      ((wide x T).filter fun v => Good (ab e (x v))).card) → k ≤ StarBases.g * ∑ v ∈ rays T, w v + b * (wide x T).card := by
    intro w k hk
    have a := average (μ := μ) ((rays T).disjSum (wide x T)) (Sum.elim w fun _ => 1)
      (Sum.elim (fun v => {e | Gp (ab e (x v))}) fun v => {e | Good (ab e (x v))}) (by
        rintro (v | v) _
        · exact Uniform.mset measurableSet_Gp _
        · exact Uniform.mset measurableSet_Good _) k (by
        filter_upwards [hk] with e he
        refine he.trans (le_of_eq ?_)
        rw [Finset.sum_disjSum]
        simp only [Sum.elim_inl, Sum.elim_inr, one_mul]
        congr 1
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases q : Gp (ab e (x v)) <;> simp [Set.indicator, q]
        · rw [Finset.card_filter]; push_cast
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases q : Good (ab e (x v)) <;> simp [Set.indicator, q])
    rw [Finset.sum_disjSum] at a
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul] at a
    refine a.trans (le_of_eq ?_)
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [h.prob_gap (hU.ne_zero v), mul_comm]
    · have q : ∀ v ∈ wide x T, μ.real {e | Good (ab e (x v))} = b := fun v _ => h.prob_good (hU.ne_zero v)
      rw [Finset.sum_congr rfl q, Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor
  · refine (key (fun _ => 1) 2 ?_).trans (le_of_eq (by simp))
    filter_upwards [h.orthonormal, h.generic (T := T) hU.ne_zero] with e he hg
    have := (pointwise hU he hg).1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  · refine (key (fun v => ((min 2 (r T v) : ℕ) : ℝ)) 3 ?_).trans (le_of_eq ?_)
    · filter_upwards [h.orthonormal, h.generic (T := T) hU.ne_zero] with e he hg
      have := (pointwise hU he hg).2
      exact_mod_cast this
    · congr 2
      have : ∑ v ∈ rays T, min 2 (r T v) = (rays T).card + (shared T).card := by
        unfold shared
        rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have := r_pos hv
        split_ifs <;> omega
      exact_mod_cast this

/-- **Double covering** (062, section 4): if no ray can be a single gap, then `n + m ≥ 25`. -/
theorem double_covering (hU : Islands.Uncolourable x T) {μ : Measure (Fin 3 → E)} (h : Uniform μ) (h0 : wide x T = ∅) :
    25 ≤ (rays T).card + (shared T).card := by
  have := (covering hU h).2
  rw [h0] at this
  by_contra n
  have k : ((rays T).card + (shared T).card : ℝ) ≤ 24 := by exact_mod_cast (by omega : (rays T).card + (shared T).card ≤ 24)
  have g1 : StarBases.g < 0.12134 := by unfold StarBases.g; linarith [StarBases.c45_lt]
  have g0 : 0 < StarBases.g := by unfold StarBases.g; linarith [StarBases.c45_gt]
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at this
  nlinarith

end

end FrameCover
