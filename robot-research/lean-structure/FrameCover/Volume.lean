import FrameCover.Closed

/-! # The volume `b` (062, section 3) -/

open MeasureTheory
open scoped InnerProductSpace ENNReal
open TriangleRules

namespace FrameCover

/-! ### Slices: the height is uniform, the azimuth is uniform and independent -/

lemma shift_pi {S : Set ℝ} (mS : MeasurableSet S) (p : ∀ θ, θ + 2 * Real.pi ∈ S ↔ θ ∈ S) :
    volume (S ∩ Set.Ioo (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) * circ S := by
  have hπ := Real.pi_pos
  have per : Function.Periodic (S.indicator fun _ => (1:ℝ)) (2 * Real.pi) := fun θ => by
    by_cases q : θ ∈ S
    · rw [Set.indicator_of_mem q, Set.indicator_of_mem ((p θ).2 q)]
    · rw [Set.indicator_of_notMem q, Set.indicator_of_notMem fun h => q ((p θ).1 h)]
  have a := per.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at a
  have c := circ_real mS
  rw [← a, intervalIntegral.integral_of_le (by linarith),
    show ∫ θ in Set.Ioc (-Real.pi) Real.pi, S.indicator (fun _ => (1:ℝ)) θ = _ from integral_indicator_one mS,
    measureReal_restrict_apply mS] at c
  have d : volume (S ∩ Set.Ioo (-Real.pi) Real.pi) = volume (S ∩ Set.Ioc (-Real.pi) Real.pi) :=
    measure_congr (Filter.EventuallyEq.inter (Filter.EventuallyEq.refl _ S) Ioo_ae_eq_Ioc)
  have f1 : volume (S ∩ Set.Ioc (-Real.pi) Real.pi) ≠ ∞ := measure_ne_top_of_subset Set.inter_subset_right (by simp)
  rw [d, ← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal (measure_ne_top circ S), ← ENNReal.ofReal_mul tp.le]
  congr 1
  have c' : (circ S).toReal = (2 * Real.pi)⁻¹ * (volume (S ∩ Set.Ioc (-Real.pi) Real.pi)).toReal := c
  rw [c']; field_simp

/-- The conditions on absolute coordinates as a set of (height, azimuth). -/
lemma sh_slice {C : Set (Fin 3 → ℝ)} (hC : MeasurableSet C) :
    StarBases.sh {p | ab ax p ∈ C} = ∫ t in (0:ℝ)..1, circ.real {θ | cy t θ ∈ C} := by
  have hπ := Real.pi_pos
  have o := ax_on
  have F : Polygon.Frame (ax 0) (ax 1) (ax 2) := ⟨o.1 0, o.1 1, o.1 2, o.2 (by decide), o.2 (by decide), o.2 (by decide)⟩
  have F' : Polygon.Frame (-ax 0) (ax 1) (ax 2) :=
    ⟨by rw [norm_neg]; exact o.1 0, o.1 1, o.1 2, by rw [inner_neg_left, F.ab, neg_zero], by rw [inner_neg_left, F.ac, neg_zero], F.bc⟩
  let P : Set (ℝ × ℝ) := {q | cy q.1 q.2 ∈ C}
  have mc : Measurable fun q : ℝ × ℝ => cy q.1 q.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact measurable_fst
    · exact ((measurable_const.sub (measurable_fst.pow_const 2)).sqrt).mul (Real.measurable_cos.comp measurable_snd).abs
    · exact ((measurable_const.sub (measurable_fst.pow_const 2)).sqrt).mul (Real.measurable_sin.comp measurable_snd).abs
  have mP : MeasurableSet P := mc hC
  -- the coordinates of `p`
  have co : ∀ (a : E), a = ax 0 ∨ a = -ax 0 → ∀ p : E, 0 < ⟪p, a⟫_ℝ →
      ab ax p = cy (Independent.ht a p) (Independent.an (ax 1) (ax 2) p) := by
    intro a ha p hp
    have p0 : p ≠ 0 := by rintro rfl; simp at hp
    have np := norm_pos_iff.2 p0
    have Fa : Polygon.Frame a (ax 1) (ax 2) := by rcases ha with rfl | rfl; exacts [F, F']
    obtain ⟨e1, e2⟩ := Independent.polar_an Fa p0
    have r0 := Real.sqrt_nonneg (1 - Independent.ht a p ^ 2)
    ext i
    fin_cases i
    · show |⟪p, ax 0⟫_ℝ| / ‖p‖ = ⟪p, a⟫_ℝ / ‖p‖
      rw [← abs_of_pos hp]
      rcases ha with rfl | rfl
      · rfl
      · rw [inner_neg_right, abs_neg]
    · show |⟪p, ax 1⟫_ℝ| / ‖p‖ = √(1 - Independent.ht a p ^ 2) * |_|
      rw [e1, abs_mul, abs_mul, abs_of_pos np, abs_of_nonneg r0]; field_simp
    · show |⟪p, ax 2⟫_ℝ| / ‖p‖ = √(1 - Independent.ht a p ^ 2) * |_|
      rw [e2, abs_mul, abs_mul, abs_of_pos np, abs_of_nonneg r0]; field_simp
  -- the volume of the chart
  have slice : ∀ t, MeasurableSet {θ | cy t θ ∈ C} := fun t => (cy_cont t).measurable hC
  have vol : volume (P ∩ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Set.Ioo (0:ℝ) 1, circ {θ | cy t θ ∈ C} := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (mP.inter (measurableSet_Ioo.prod measurableSet_Ioo)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
    · rw [Set.indicator_of_mem ht, ← shift_pi (slice t) fun θ => by show cy _ _ ∈ C ↔ cy _ _ ∈ C; rw [cy_per]]
      congr 1; ext θ
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht, h.2⟩⟩
    · rw [Set.indicator_of_notMem ht]
      have : Prod.mk t ⁻¹' (P ∩ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun θ h => ht h.2.1
      rw [this, measure_empty]
  -- both halves of the ball
  have half : ∀ a : E, a = ax 0 ∨ a = -ax 0 → TenBases.ballMeasure ({p | ab ax p ∈ C} ∩ {p | 0 < ⟪p, a⟫_ℝ}) =
      ENNReal.ofReal (1 / 3) * volume (P ∩ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    intro a ha
    have Fa : Polygon.Frame a (ax 1) (ax 2) := by rcases ha with rfl | rfl; exacts [F, F']
    rw [← Independent.ball_cyl Fa mP]
    congr 1; ext p
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h2, ?_⟩
      show cy _ _ ∈ C; rw [← co a ha p h2]; exact h1
    · rintro ⟨h2, h1⟩; refine ⟨?_, h2⟩
      show ab ax p ∈ C; rw [co a ha p h2]; exact h1
  have z : TenBases.ballMeasure {p | ⟪p, ax 0⟫_ℝ = 0} = 0 := by
    unfold TenBases.ballMeasure
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq ?_)) zero_le
    have : {p : E | ⟪p, ax 0⟫_ℝ = 0} = ((ℝ ∙ ax 0)ᗮ : Submodule ℝ E) := by
      ext p; exact (Submodule.mem_orthogonal_singleton_iff_inner_left).symm
    rw [this]
    refine Measure.addHaar_submodule _ _ fun ht => ?_
    have m : ax 0 ∈ ((ℝ ∙ ax 0)ᗮ : Submodule ℝ E) := by rw [ht]; trivial
    have := (Submodule.mem_orthogonal_singleton_iff_inner_left).1 m
    rw [real_inner_self_eq_norm_sq, o.1 0] at this; norm_num at this
  have mX : MeasurableSet {p | ab ax p ∈ C} := (measurable_ab.comp (measurable_const.prodMk measurable_id)) hC
  have all : TenBases.ballMeasure {p | ab ax p ∈ C} = 2 * (ENNReal.ofReal (1 / 3) *
      volume (P ∩ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
    have mh : ∀ a : E, MeasurableSet {p : E | 0 < ⟪p, a⟫_ℝ} := fun a => (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
    rw [two_mul]
    nth_rw 1 [← half _ (.inl rfl)]
    rw [← half _ (.inr rfl), ← measure_union (Set.disjoint_left.2 fun p h1 h2 => by
      have h1 : 0 < ⟪p, ax 0⟫_ℝ := h1.2
      have h2 : 0 < ⟪p, -ax 0⟫_ℝ := h2.2
      rw [inner_neg_right] at h2; linarith) (mX.inter (mh _))]
    refine measure_congr ?_
    have n : ∀ᵐ p ∂TenBases.ballMeasure, ¬⟪p, ax 0⟫_ℝ = 0 := ae_iff.2 (by simpa using z)
    filter_upwards [n] with p hp
    refine propext ⟨fun h => ?_, fun h => h.elim (fun h => h.1) fun h => h.1⟩
    rcases lt_or_gt_of_ne hp with q | q
    · right; exact ⟨h, by show 0 < ⟪p, -ax 0⟫_ℝ; rw [inner_neg_right]; linarith⟩
    · left; exact ⟨h, q⟩
  have mt : Measurable fun t => circ {θ | cy t θ ∈ C} := measurable_measure_prodMk_left mP
  have int : ∫ t in (0:ℝ)..1, circ.real {θ | cy t θ ∈ C} = (∫⁻ t in Set.Ioo (0:ℝ) 1, circ {θ | cy t θ ∈ C}).toReal := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_toReal mt.aemeasurable (Filter.Eventually.of_forall fun t => measure_lt_top _ _)
  rw [int]
  unfold StarBases.sh Measure.real
  rw [all, vol, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal tp.le]
  simp only [ENNReal.toReal_ofNat]
  field_simp; ring

/-! ### `b = g - 3 ·` (failure at one coordinate) -/

/-- Failure at the coordinate `i`. -/
def Fail (i : Fin 3) (c : Fin 3 → ℝ) : Prop := Gp c ∧ ¬One c i

lemma measurableSet_Fail (i : Fin 3) : MeasurableSet {c : Fin 3 → ℝ | Fail i c} := measurableSet_Gp.inter (measurableSet_One i).compl

lemma fail_same (i : Fin 3) : StarBases.sh {p | ab ax p ∈ {c | Fail i c}} = StarBases.sh {p | ab ax p ∈ {c | Fail 0 c}} := by
  obtain ⟨j, k, d⟩ := ex_D3 i
  obtain ⟨σ, s0, s1, s2⟩ := perm_of (i := 0) (j := 1) (k := 2) (by unfold D3; decide) d
  have h := ball_frame (e := fun l => ax (σ l)) (ax_on.comp σ σ.injective) {c | Fail 0 c}
  unfold StarBases.sh Measure.real
  rw [← h]
  congr 3; ext p
  show Fail i (ab ax p) ↔ Fail 0 (fun l => ab ax p (σ l))
  unfold Fail
  refine and_congr ⟨fun g l => g (σ l), fun g l => by simpa using g (σ.symm l)⟩ (not_congr ?_)
  rw [one_iff _ d, one_iff _ (i := 0) (j := 1) (k := 2) (by unfold D3; decide), s0, s1, s2]

/-- Two different failures exclude each other (the origin excepted). -/
lemma fail_one {p : E} (p0 : p ≠ 0) {i j : Fin 3} (hi : Fail i (ab ax p)) (hj : Fail j (ab ax p)) : i = j := by
  by_contra n
  obtain ⟨k, d⟩ := ex_D3' n
  have s := row_sum ax_on p0 d
  have a := not_lt.1 fun q => hi.2 (one_of_half (ab_nonneg _ _ _) q)
  have b := not_lt.1 fun q => hj.2 (one_of_half (ab_nonneg _ _ _) q)
  have := hi.1 k
  linarith

lemma g_split : StarBases.g = b + 3 * StarBases.sh {p | ab ax p ∈ {c | Fail 0 c}} := by
  have fin : IsFiniteMeasure TenBases.ballMeasure := ⟨by rw [TenBases.ballMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
  have ms : ∀ {C : Set (Fin 3 → ℝ)}, MeasurableSet C → MeasurableSet {p | ab ax p ∈ C} := fun hC =>
    (measurable_ab.comp (measurable_const.prodMk measurable_id)) hC
  have n0 : ∀ᵐ p ∂TenBases.ballMeasure, p ≠ 0 := by
    unfold TenBases.ballMeasure; exact ae_restrict_of_ae (Measure.ae_ne volume 0)
  have I : ∀ {X : Set E}, MeasurableSet X → ∫ p, X.indicator (fun _ => (1:ℝ)) p ∂TenBases.ballMeasure = TenBases.ballMeasure.real X :=
    fun hX => integral_indicator_one hX
  have J : ∀ {X : Set E}, MeasurableSet X → Integrable (X.indicator fun _ => (1:ℝ)) TenBases.ballMeasure := fun hX =>
    (integrable_const (1:ℝ)).indicator hX
  have m1 := ms measurableSet_Gp; have m2 := ms measurableSet_Good; have m3 := fun i => ms (measurableSet_Fail i)
  have e : TenBases.ballMeasure.real {p | ab ax p ∈ {c | Gp c}} = TenBases.ballMeasure.real {p | ab ax p ∈ {c | Good c}} +
      ∑ i, TenBases.ballMeasure.real {p | ab ax p ∈ {c | Fail i c}} := by
    rw [← I m1, ← I m2, Finset.sum_congr rfl fun i _ => (I (m3 i)).symm, ← integral_finset_sum _ fun i _ => J (m3 i),
      ← integral_add (J m2) (integrable_finset_sum _ fun i _ => J (m3 i))]
    refine integral_congr_ae ?_
    filter_upwards [n0] with p p0
    show {p | ab ax p ∈ {c | Gp c}}.indicator (fun _ => (1:ℝ)) p = {p | ab ax p ∈ {c | Good c}}.indicator (fun _ => (1:ℝ)) p +
      ∑ i, {p | ab ax p ∈ {c | Fail i c}}.indicator (fun _ => (1:ℝ)) p
    have i0 : ∀ {X : Set E}, p ∉ X → X.indicator (fun _ => (1:ℝ)) p = 0 := fun h => Set.indicator_of_notMem h _
    have i1 : ∀ {X : Set E}, p ∈ X → X.indicator (fun _ => (1:ℝ)) p = 1 := fun h => Set.indicator_of_mem h _
    by_cases g : Gp (ab ax p)
    swap
    · have h1 : p ∉ {p | ab ax p ∈ {c | Gp c}} := g
      have h2 : p ∉ {p | ab ax p ∈ {c | Good c}} := fun h => g h.1
      have h3 : ∀ i, p ∉ {p | ab ax p ∈ {c | Fail i c}} := fun i h => g h.1
      rw [i0 h1, i0 h2, Finset.sum_eq_zero fun i _ => i0 (h3 i)]; norm_num
    have h1 : p ∈ {p | ab ax p ∈ {c | Gp c}} := g
    by_cases o : ∀ i, One (ab ax p) i
    · have h2 : p ∈ {p | ab ax p ∈ {c | Good c}} := ⟨g, o⟩
      have h3 : ∀ i, p ∉ {p | ab ax p ∈ {c | Fail i c}} := fun i h => h.2 (o i)
      rw [i1 h1, i1 h2, Finset.sum_eq_zero fun i _ => i0 (h3 i)]; norm_num
    · have h2 : p ∉ {p | ab ax p ∈ {c | Good c}} := fun h => o h.2
      push Not at o
      obtain ⟨i, hi⟩ := o
      have h3 : p ∈ {p | ab ax p ∈ {c | Fail i c}} := ⟨g, hi⟩
      have h4 : ∀ j ∈ Finset.univ, j ≠ i → {p | ab ax p ∈ {c | Fail j c}}.indicator (fun _ => (1:ℝ)) p = 0 := fun j _ ji =>
        i0 fun h => ji (fail_one p0 h h3)
      rw [Finset.sum_eq_single i h4 (fun h => absurd (Finset.mem_univ i) h), i1 h1, i0 h2, i1 h3, zero_add]
  have f : ∀ i, TenBases.ballMeasure.real {p | ab ax p ∈ {c | Fail i c}} = TenBases.ballMeasure.real {p | ab ax p ∈ {c | Fail 0 c}} :=
    fun i => (div_left_inj' StarBases.ball_pos.ne').1 (fail_same i)
  rw [Finset.sum_congr rfl fun i _ => f i, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← sh_Gp]
  show TenBases.ballMeasure.real {p | ab ax p ∈ {c | Gp c}} / _ = TenBases.ballMeasure.real {p | ab ax p ∈ {c | Good c}} / _ + 3 * (_ / _)
  rw [e, nsmul_eq_mul]; push_cast; ring

/-! ### The two integrals -/

noncomputable def fA (t : ℝ) : ℝ := Real.arcsin (t ^ 2 / (1 - t ^ 2))
noncomputable def fD (t : ℝ) : ℝ := Real.arccos (√2 / (1 + t))
/-- The first antiderivative of the text. -/
noncomputable def G1 (t : ℝ) : ℝ := t * Real.arcsin (t ^ 2 / (1 - t ^ 2)) + √2 * Real.arcsin (√2 * t) - 2 * Real.arctan (t / √(1 - 2 * t ^ 2))
/-- The second antiderivative of the text, `arcosh y = log (y + √(y²-1))`. -/
noncomputable def G2 (t : ℝ) : ℝ := (1 + t) * Real.arccos (√2 / (1 + t)) - √2 * Real.log ((1 + t) / √2 + √(((1 + t) / √2) ^ 2 - 1))

lemma cont_fA : ContinuousOn fA (Set.Icc 0 (1 / 2)) := by
  refine Real.continuous_arcsin.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
  nlinarith [ht.1, ht.2]

lemma cont_fD : ContinuousOn fD (Set.Icc (√2 - 1) (1 / 2)) := by
  refine Real.continuous_arccos.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
  have := s2_gt; have := ht.1; linarith

lemma int_fA : ∫ t in (0:ℝ)..(1 / 2), fA t = 3 / 2 * Real.arcsin (1 / 3) + √2 * Real.pi / 4 - Real.pi / 2 := by
  have nz : ∀ t ∈ Set.Icc (0:ℝ) (1 / 2), 1 - t ^ 2 ≠ 0 ∧ 0 < 1 - 2 * t ^ 2 := fun t ht => ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have c : ContinuousOn G1 (Set.Icc 0 (1 / 2)) := by
    unfold G1
    refine ((continuousOn_id.mul cont_fA).add (by fun_prop)).sub (continuousOn_const.mul
      (Real.continuous_arctan.comp_continuousOn (ContinuousOn.div continuousOn_id (by fun_prop) fun t ht => ?_)))
    exact (Real.sqrt_pos.2 (nz t ht).2).ne'
  have d : ∀ t ∈ Set.Ioo (0:ℝ) (1 / 2), HasDerivAt G1 (fA t) t := by
    intro t ht
    obtain ⟨n1, n2⟩ := nz t ⟨ht.1.le, ht.2.le⟩
    have r : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    set w := √(1 - 2 * t ^ 2) with hw
    have w0 : 0 < w := Real.sqrt_pos.2 n2
    have w2 : w ^ 2 = 1 - 2 * t ^ 2 := Real.sq_sqrt n2.le
    have q1 : t ^ 2 / (1 - t ^ 2) < 1 := by rw [div_lt_one r]; nlinarith
    have q0 : 0 ≤ t ^ 2 / (1 - t ^ 2) := by positivity
    have e1 : √(1 - (t ^ 2 / (1 - t ^ 2)) ^ 2) = w / (1 - t ^ 2) := by
      rw [show 1 - (t ^ 2 / (1 - t ^ 2)) ^ 2 = (w / (1 - t ^ 2)) ^ 2 by rw [div_pow, div_pow, w2]; field_simp; ring, Real.sqrt_sq (by positivity)]
    have e2 : √(1 - (√2 * t) ^ 2) = w := by rw [hw, mul_pow, sq2]
    have a2 : √2 * t < 1 := by have := s2_lt; have := s2_gt; nlinarith [ht.1, ht.2]
    have a0 : 0 < √2 * t := mul_pos (by positivity) ht.1
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / (1 - t ^ 2)) (2 * t / (1 - t ^ 2) ^ 2) t := by
      have := (hasDerivAt_pow 2 t).div ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_pow 2 t)) n1
      refine this.congr_deriv ?_
      simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp; ring
    have h2 := (Real.hasDerivAt_arcsin (by linarith : t ^ 2 / (1 - t ^ 2) ≠ -1) q1.ne).comp t h1
    have h3 := (Real.hasDerivAt_arcsin (by linarith : √2 * t ≠ -1) a2.ne).comp t ((hasDerivAt_id t).const_mul √2)
    have h4 : HasDerivAt (fun t : ℝ => √(1 - 2 * t ^ 2)) (-(2 * t) / w) t := by
      have := (((hasDerivAt_pow 2 t).const_mul 2).const_sub 1).sqrt n2.ne'
      convert this using 1; rw [← hw]; field_simp; try simp
    have h5 := (Real.hasDerivAt_arctan (t / w)).comp t ((hasDerivAt_id t).div h4 w0.ne')
    have h := (((hasDerivAt_id t).mul h2).add (h3.const_mul √2)).sub (h5.const_mul 2)
    refine h.congr_deriv ?_
    rw [e1, e2]
    have e3 : 1 / (1 + (t / w) ^ 2) = w ^ 2 / (1 - t ^ 2) := by
      have q : w ^ 2 * (1 + (t / w) ^ 2) = w ^ 2 + t ^ 2 := by field_simp
      rw [div_eq_div_iff (by positivity) r.ne', q, w2]; ring
    have k1 : t * (1 / (w / (1 - t ^ 2)) * (2 * t / (1 - t ^ 2) ^ 2)) = 2 * t ^ 2 / ((1 - t ^ 2) * w) := by field_simp
    have k2 : √2 * (1 / w * (√2 * 1)) = 2 / w := by
      rw [show √2 * (1 / w * (√2 * 1)) = √2 ^ 2 / w by ring, sq2]
    have k3 : 2 * (w ^ 2 / (1 - t ^ 2) * ((1 * w - t * (-(2 * t) / w)) / w ^ 2)) = 2 / ((1 - t ^ 2) * w) := by
      have : 1 * w - t * (-(2 * t) / w) = 1 / w := by field_simp; rw [w2]; ring
      rw [this]; field_simp
    have k4 : 2 * t ^ 2 / ((1 - t ^ 2) * w) + 2 / w - 2 / ((1 - t ^ 2) * w) = 0 := by field_simp; ring
    show 1 * fA t + t * (1 / (w / (1 - t ^ 2)) * (2 * t / (1 - t ^ 2) ^ 2)) + √2 * (1 / w * (√2 * 1)) -
      2 * (1 / (1 + (t / w) ^ 2) * ((1 * w - t * (-(2 * t) / w)) / w ^ 2)) = fA t
    rw [e3, k1, k2, k3]; linarith
  have i : IntervalIntegrable fA volume 0 (1 / 2) := ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le (by norm_num)]; exact cont_fA)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) c d i]
  have s := sq2
  have s0 : (0:ℝ) < √2 := by positivity
  have v1 : √2 * (1 / 2) = √2 / 2 := by ring
  have v2 : Real.arcsin (√2 / 2) = Real.pi / 4 := by
    rw [← Real.sin_pi_div_four]; exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have v3 : (1 / 2 : ℝ) / √(1 - 2 * (1 / 2) ^ 2) = 1 / √2 := by
    rw [show (1:ℝ) - 2 * (1 / 2) ^ 2 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]; field_simp; exact s
  -- `2 arctan (1/√2) = π/2 - arcsin (1/3)`
  have v4 : 2 * Real.arctan (1 / √2) = Real.pi / 2 - Real.arcsin (1 / 3) := by
    have a1 : 0 < Real.arctan (1 / √2) := Real.arctan_pos.2 (by positivity)
    have a2 : Real.arctan (1 / √2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have c2 : Real.cos (Real.arctan (1 / √2)) ^ 2 = 2 / 3 := by
      rw [Real.cos_sq_arctan, div_pow, s]; norm_num
    have c3 : Real.cos (2 * Real.arctan (1 / √2)) = 1 / 3 := by rw [Real.cos_two_mul, c2]; norm_num
    rw [← Real.arccos_eq_pi_div_two_sub_arcsin, ← c3, Real.arccos_cos (by linarith) (by linarith)]
  unfold G1
  rw [v1, v2, v3, show 2 * Real.arctan (1 / √2) = _ from v4]
  norm_num
  ring

lemma int_fD : ∫ t in (√2 - 1)..(1 / 2), fD t = 3 / 2 * Real.arcsin (1 / 3) - √2 * Real.log 2 / 2 := by
  have s := sq2
  have s0 : (0:ℝ) < √2 := by positivity
  have l := s2_lt; have g := s2_gt
  have c : ContinuousOn G2 (Set.Icc (√2 - 1) (1 / 2)) := by
    unfold G2
    refine ((by fun_prop : ContinuousOn (fun t : ℝ => 1 + t) _).mul cont_fD).sub (continuousOn_const.mul
      (ContinuousOn.log (by fun_prop) fun t ht => ?_))
    have : 0 < (1 + t) / √2 := div_pos (by have := ht.1; linarith) s0
    have := Real.sqrt_nonneg (((1 + t) / √2) ^ 2 - 1)
    positivity
  have d : ∀ t ∈ Set.Ioo (√2 - 1) (1 / 2), HasDerivAt G2 (fD t) t := by
    intro t ht
    have t1 : √2 < 1 + t := by linarith [ht.1]
    have p : 0 < 1 + t := by linarith
    have n : 0 < (1 + t) ^ 2 - 2 := by nlinarith
    set w := √((1 + t) ^ 2 - 2) with hw
    have w0 : 0 < w := Real.sqrt_pos.2 n
    have w2 : w ^ 2 = (1 + t) ^ 2 - 2 := Real.sq_sqrt n.le
    have e1 : √(1 - (√2 / (1 + t)) ^ 2) = w / (1 + t) := by
      rw [show 1 - (√2 / (1 + t)) ^ 2 = (w / (1 + t)) ^ 2 by rw [div_pow, div_pow, w2, s]; field_simp, Real.sqrt_sq (by positivity)]
    have e2 : √(((1 + t) / √2) ^ 2 - 1) = w / √2 := by
      rw [show ((1 + t) / √2) ^ 2 - 1 = (w / √2) ^ 2 by rw [div_pow, div_pow, w2, s]; ring, Real.sqrt_sq (by positivity)]
    have q1 : √2 / (1 + t) < 1 := by rw [div_lt_one p]; exact t1
    have q0 : 0 < √2 / (1 + t) := by positivity
    have h0 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
    have h1 : HasDerivAt (fun t : ℝ => √2 / (1 + t)) (-√2 / (1 + t) ^ 2) t := by
      have := (hasDerivAt_const t √2).div h0 p.ne'
      convert this using 1; simp
    have h2 := (Real.hasDerivAt_arccos (by linarith : √2 / (1 + t) ≠ -1) q1.ne).comp t h1
    have m : ((1 + t) / √2) ^ 2 - 1 ≠ 0 := by
      rw [div_pow, s]; intro h; linarith
    have h3 := (((h0.div_const √2).pow 2).sub_const 1).sqrt m
    have h4 := (h0.div_const √2).add h3
    have pos : (1 + t) / √2 + √(((1 + t) / √2) ^ 2 - 1) ≠ 0 := by rw [e2]; positivity
    have h5 := h4.log pos
    have h := (h0.mul h2).sub (h5.const_mul √2)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.add_apply]
    rw [e1, e2]
    have k : (1 + t) * (-(1 / (w / (1 + t))) * (-√2 / (1 + t) ^ 2)) = √2 / w := by field_simp
    have k1 : 1 / √2 + 2 * ((1 + t) / √2) * (1 / √2) / (2 * (w / √2)) = (w + (1 + t)) / (√2 * w) := by field_simp
    have k2 : (1 + t) / √2 + w / √2 = (w + (1 + t)) / √2 := by ring
    have p2 : w + (1 + t) ≠ 0 := by positivity
    have k3 : √2 * ((w + (1 + t)) / (√2 * w) / ((w + (1 + t)) / √2)) = √2 / w := by field_simp
    have k4 : ((2:ℕ):ℝ) * ((1 + t) / √2) ^ (2 - 1) = 2 * ((1 + t) / √2) := by norm_num
    show 1 * fD t + (1 + t) * (-(1 / (w / (1 + t))) * (-√2 / (1 + t) ^ 2)) - _ = fD t
    rw [k4, k1, k2, k3, k]; ring
  have i : IntervalIntegrable fD volume (√2 - 1) (1 / 2) := ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le (by linarith)]; exact cont_fD)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) c d i]
  unfold G2
  have v1 : (1 + (√2 - 1)) = √2 := by ring
  have v2 : √(((1 + 1 / 2) / √2) ^ 2 - 1) = 1 / (2 * √2) := by
    rw [show ((1 + 1 / 2) / √2) ^ 2 - 1 = (1 / (2 * √2)) ^ 2 by rw [div_pow, div_pow, mul_pow, s]; norm_num, Real.sqrt_sq (by positivity)]
  have v3 : (1 + 1 / 2) / √2 + 1 / (2 * √2) = √2 := by field_simp; rw [s]; norm_num
  have v4 : Real.arccos (√2 / (1 + 1 / 2)) = Real.arcsin (1 / 3) := by
    rw [Real.arccos_eq_arcsin (by positivity)]
    congr 1
    rw [show 1 - (√2 / (1 + 1 / 2)) ^ 2 = (1 / 3) ^ 2 by rw [div_pow, s]; norm_num, Real.sqrt_sq (by norm_num)]
  rw [v1, v2, v3, v4, div_self s0.ne', Real.arccos_one, Real.log_sqrt (by norm_num)]
  norm_num
  ring

/-! ### The value -/

/-- The share of the phases with a gap and (1) at the first coordinate. -/
noncomputable def Q (t : ℝ) : ℝ := circ.real {θ | cy t θ ∈ {c | Fail 0 c}}

lemma Q_split (t : ℝ) : Q t = A t - circ.real {θ | Gp (cy t θ) ∧ One (cy t θ) 0} := by
  have m1 : MeasurableSet {θ | Gp (cy t θ) ∧ One (cy t θ) 0} := (cy_cont t).measurable (measurableSet_Gp.inter (measurableSet_One 0))
  have : {θ | cy t θ ∈ {c | Fail 0 c}} = {θ | Gp (cy t θ)} \ {θ | Gp (cy t θ) ∧ One (cy t θ) 0} := by
    ext θ; exact ⟨fun h => ⟨h.1, fun k => h.2 k.2⟩, fun h => ⟨h.1, fun k => h.2 ⟨h.1, k⟩⟩⟩
  unfold Q A
  rw [this]
  exact measureReal_diff (s₁ := {θ | Gp (cy t θ)}) (s₂ := {θ | Gp (cy t θ) ∧ One (cy t θ) 0}) (fun θ h => h.1) m1

lemma Q_low {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ √2 - 1) : Q t = 2 / Real.pi * fA t := by
  have l := s2_lt
  have e : {θ | Gp (cy t θ) ∧ One (cy t θ) 0} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun θ hθ => by
    have := one_low hθ.1 (i := 0) (j := 1) (k := 2) (by unfold D3; decide) (cy_nonneg h0 θ 0) (cy_sum (by nlinarith) θ) hθ.2
    exact absurd (show √2 - 1 < t from this) (by linarith)
  rw [Q_split, e, A_eq (by nlinarith)]; simp [fA]

lemma Q_mid {t : ℝ} (h : √2 - 1 ≤ t) (h' : t ≤ 1 / 2) : Q t = 2 / Real.pi * (fA t - fD t) := by
  have g := s2_gt
  rw [Q_split, A_eq (by nlinarith), circ_band (S := {θ | Gp (cy t θ) ∧ One (cy t θ) 0}) kb_mem.1 kb_mem.2 (fun θ q => (first_iff h h' θ).1 q) fun θ q =>
    (first_iff h h' θ).2 q.1 q.2.weak, arcsin_kb (by linarith)]
  unfold fA fD; ring

lemma Q_high {t : ℝ} (h : 1 / 2 < t) : Q t = 0 := by
  have : {θ | cy t θ ∈ {c | Fail 0 c}} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun θ hθ =>
    hθ.2 (one_of_half (cy_nonneg (by linarith) θ 0) (by show 1 / 4 < t ^ 2; nlinarith))
  unfold Q; rw [this]; simp

/-- **062, item 3**: `b = 1 - 3 √2 log 2 / π`. -/
theorem b_eq : b = 1 - 3 * √2 * Real.log 2 / Real.pi := by
  have hπ := Real.pi_pos
  have g := s2_gt; have l := s2_lt
  have mP : MeasurableSet {q : ℝ × ℝ | cy q.1 q.2 ∈ {c | Fail 0 c}} := by
    have mc : Measurable fun q : ℝ × ℝ => cy q.1 q.2 := by
      refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      · exact measurable_fst
      · exact ((measurable_const.sub (measurable_fst.pow_const 2)).sqrt).mul (Real.measurable_cos.comp measurable_snd).abs
      · exact ((measurable_const.sub (measurable_fst.pow_const 2)).sqrt).mul (Real.measurable_sin.comp measurable_snd).abs
    exact mc (measurableSet_Fail 0)
  have mQ : Measurable Q := (measurable_measure_prodMk_left mP).ennreal_toReal
  have iQ : ∀ a b, IntervalIntegrable Q volume a b := fun a b =>
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun mQ.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
      show ‖circ.real _‖ ≤ ‖(1:ℝ)‖
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_one]; exact measureReal_le_one)
  have iA : IntervalIntegrable fA volume 0 (1 / 2) := ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le (by norm_num)]; exact cont_fA)
  have iA1 : IntervalIntegrable fA volume 0 (√2 - 1) := iA.mono_set (by
    rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1 / 2 by norm_num), Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))
  have iA2 : IntervalIntegrable fA volume (√2 - 1) (1 / 2) := iA.mono_set (by
    rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1 / 2 by norm_num), Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)
  have iD : IntervalIntegrable fD volume (√2 - 1) (1 / 2) := ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le (by linarith)]; exact cont_fD)
  have I1 : ∫ t in (0:ℝ)..(√2 - 1), Q t = 2 / Real.pi * ∫ t in (0:ℝ)..(√2 - 1), fA t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht; exact Q_low ht.1 ht.2
  have I2 : ∫ t in (√2 - 1)..(1 / 2), Q t = 2 / Real.pi * ((∫ t in (√2 - 1)..(1 / 2), fA t) - ∫ t in (√2 - 1)..(1 / 2), fD t) := by
    rw [← intervalIntegral.integral_sub iA2 iD, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht; exact Q_mid ht.1 ht.2
  have I3 : ∫ t in (1 / 2 : ℝ)..1, Q t = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => Q_high ht.1
  have S := sh_slice (measurableSet_Fail 0)
  have S' : StarBases.sh {p | ab ax p ∈ {c | Fail 0 c}} = ∫ t in (0:ℝ)..1, Q t := S
  rw [← intervalIntegral.integral_add_adjacent_intervals (iQ 0 (1 / 2)) (iQ (1 / 2) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (iQ 0 (√2 - 1)) (iQ (√2 - 1) (1 / 2)), I1, I2, I3] at S'
  have add := intervalIntegral.integral_add_adjacent_intervals iA1 iA2
  rw [int_fA] at add
  rw [int_fD] at S'
  have k := g_split
  have c45 : StarBases.c45 = √2 / 2 := by
    unfold StarBases.c45; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith [sq2]
  unfold StarBases.g at k
  rw [c45] at k
  have : StarBases.sh {p | ab ax p ∈ {c | Fail 0 c}} = √2 / 2 - 1 + √2 * Real.log 2 / Real.pi := by
    rw [S', add_zero, ← mul_add, show (∫ t in (0:ℝ)..(√2 - 1), fA t) + ((∫ t in (√2 - 1)..(1 / 2), fA t) -
      (3 / 2 * Real.arcsin (1 / 3) - √2 * Real.log 2 / 2)) = √2 * Real.pi / 4 - Real.pi / 2 + √2 * Real.log 2 / 2 by linarith]
    field_simp; ring
  rw [this] at k
  have : b = 3 * (√2 / 2) - 2 - 3 * (√2 / 2 - 1 + √2 * Real.log 2 / Real.pi) := by linarith
  rw [this]; ring

end FrameCover
