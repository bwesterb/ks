import TenBases.Defs

/-!
Volume of the double cone `{u : t0 ‖u‖² < ⟪u,a⟫²}` in the unit ball (Archimedes' hat-box
theorem in the form needed), the bound for the "all three small" event by inclusion–exclusion,
and the numerical inequality `9 Z0 + 49 Q0 < 4π/3`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace TenBases

theorem ballMeasure_univ : ballMeasure Set.univ = ENNReal.ofReal (4 / 3 * Real.pi) := by
  rw [ballMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  congr 1; ring

instance : IsFiniteMeasure ballMeasure :=
  ⟨by rw [ballMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

theorem sqrt_t0_lt : Real.sqrt t0 < 0.69686 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num [t0]

theorem sqrt_t0_pos : 0 < Real.sqrt t0 := Real.sqrt_pos.2 (by norm_num [t0])

theorem sqrt_t0_sq : Real.sqrt t0 ^ 2 = t0 := Real.sq_sqrt (by norm_num [t0])

theorem constants_lt : 9 * Z0 + 49 * Q0 < 4 / 3 * Real.pi := by
  have hc := sqrt_t0_lt
  have hq : Real.sqrt (18 / 607) < 0.17221 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi := Real.pi_gt_d2
  have h1 : 0 < 25.08696 - 36 * Real.sqrt t0 := by linarith
  have h2 : 3.14 * (25.3333 - 36 * Real.sqrt t0) < Real.pi * (25.3333 - 36 * Real.sqrt t0) :=
    mul_lt_mul_of_pos_right hpi (by linarith)
  unfold Z0 Q0
  nlinarith

/-- area/π of the slice of the cone at height `x` -/
noncomputable def g (x : ℝ) : ℝ := max (min (1 - x ^ 2) (643 / 607 * x ^ 2)) 0

theorem g_cont : Continuous g := by unfold g; fun_prop

theorem g_nonneg (x : ℝ) : 0 ≤ g x := le_max_right _ _

theorem g_eq_indicator : g = Set.indicator (Set.Ioc (-1) 1) g := by
  funext x
  by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
  · simp [hx]
  · rw [Set.indicator_of_notMem hx]
    have : 1 - x ^ 2 ≤ 0 := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h <;> nlinarith
    exact max_eq_right ((min_le_left _ _).trans this)

theorem g_integrable : Integrable g := by
  rw [g_eq_indicator, integrable_indicator_iff measurableSet_Ioc]
  exact g_cont.integrableOn_Ioc

theorem integral_g : ∫ x, g x = 4 / 3 * (1 - Real.sqrt t0) := by
  have hc0 := sqrt_t0_pos
  have hc1 := sqrt_t0_lt
  have hcc : Real.sqrt t0 ^ 2 = 607 / 1250 := sqrt_t0_sq
  set c := Real.sqrt t0 with hc
  rw [g_eq_indicator, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => g_cont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-c)) (hi (-c) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-c) c) (hi c 1)]
  have e1 : ∫ x in (-1)..(-c), g x = ∫ x in (-1)..(-c), (1 - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx2 : 607 / 1250 ≤ x ^ 2 := by nlinarith [hx.1, hx.2]
    have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    simp only [g]
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  have e2 : ∫ x in (-c)..c, g x = ∫ x in (-c)..c, (643 / 607 * x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx2 : x ^ 2 ≤ 607 / 1250 := by nlinarith [hx.1, hx.2]
    simp only [g]
    rw [min_eq_right (by linarith), max_eq_left (by positivity)]
  have e3 : ∫ x in c..1, g x = ∫ x in c..1, (1 - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx2 : 607 / 1250 ≤ x ^ 2 := by nlinarith [hx.1, hx.2]
    have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    simp only [g]
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  rw [e1, e2, e3]
  have hs : ∀ a b : ℝ, ∫ x in a..b, (1 - x ^ 2) = (b - a) - (b ^ 3 - a ^ 3) / 3 := by
    intro a b
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _), integral_pow]
    simp
    norm_num
  rw [hs, hs, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  have h3 : c ^ 3 = 607 / 1250 * c := by rw [pow_succ, hcc]
  have h3' : (-c) ^ 3 = -(607 / 1250 * c) := by rw [Odd.neg_pow (by decide), h3]
  rw [h3', h3]
  ring

/-- The cone in the unit ball, in coordinates `ℝ × ℝ²` (first coordinate along the axis). -/
def Wcone : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ t0 * (p.1 ^ 2 + ‖p.2‖ ^ 2) < p.1 ^ 2}

theorem measurableSet_Wcone : MeasurableSet Wcone := by
  have h1 : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 2) |
      t0 * (p.1 ^ 2 + ‖p.2‖ ^ 2) < p.1 ^ 2} := isOpen_lt (by fun_prop) (by fun_prop)
  exact (h1.inter h2).measurableSet

theorem slice_Wcone (x : ℝ) :
    Prod.mk x ⁻¹' Wcone = Metric.ball 0 (Real.sqrt (min (1 - x ^ 2) (643 / 607 * x ^ 2))) := by
  ext y
  simp only [Set.mem_preimage, Wcone, Set.mem_ofPred_eq, mem_ball_zero_iff,
    Real.lt_sqrt (norm_nonneg y), lt_min_iff, t0]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem volume_Wcone : volume Wcone = ENNReal.ofReal (4 / 3 * Real.pi * (1 - Real.sqrt t0)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_Wcone]
  have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' Wcone) = ENNReal.ofReal (g x) * ENNReal.ofReal Real.pi := by
    intro x
    rw [slice_Wcone, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    congr 2
    unfold g
    rcases le_total 0 (min (1 - x ^ 2) (643 / 607 * x ^ 2)) with h | h
    · rw [Real.sq_sqrt h, max_eq_left h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h]; simp
  simp_rw [this]
  have hpos : 0 ≤ 4 / 3 * (1 - Real.sqrt t0) := by have := sqrt_t0_lt; linarith
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal g_integrable (Filter.Eventually.of_forall g_nonneg),
    integral_g, ← ENNReal.ofReal_mul hpos]
  congr 1; ring

/-- Coordinates of `u` in an orthonormal basis, split as (first, last two). -/
noncomputable def coords (b : OrthonormalBasis (Fin 3) ℝ E) (u : E) :
    ℝ × EuclideanSpace ℝ (Fin 2) :=
  (b.repr u 0, WithLp.toLp 2 (fun j => b.repr u (Fin.succ j)))

theorem coords_measurePreserving (b : OrthonormalBasis (Fin 3) ℝ E) :
    MeasurePreserving (coords b) volume volume := by
  have h1 := b.measurePreserving_repr
  have h2 := PiLp.volume_preserving_ofLp (Fin 3)
  have h3 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h4 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin 2 → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact h4.comp (h3.comp (h2.comp h1))

theorem coords_fst (b : OrthonormalBasis (Fin 3) ℝ E) (u : E) : (coords b u).1 = ⟪u, b 0⟫_ℝ := by
  rw [coords, b.repr_apply_apply, real_inner_comm]

theorem coords_norm (b : OrthonormalBasis (Fin 3) ℝ E) (u : E) :
    (coords b u).1 ^ 2 + ‖(coords b u).2‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp [coords]
  ring

theorem exists_basis (a : E) (ha : ‖a‖ = 1) : ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = a := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => a) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [ha]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin 3) (by simp) hv
  exact ⟨b, hb 0 rfl⟩

theorem measurableSet_cone (a : E) : MeasurableSet {u : E | t0 * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2} :=
  (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

/-- hat-box: the double cone around a unit vector -/
theorem measure_cone (a : E) (ha : ‖a‖ = 1) :
    ballMeasure {u : E | t0 * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2}
      = ENNReal.ofReal (4 / 3 * Real.pi * (1 - Real.sqrt t0)) := by
  obtain ⟨b, rfl⟩ := exists_basis a ha
  rw [ballMeasure, Measure.restrict_apply (measurableSet_cone _), ← volume_Wcone,
    ← (coords_measurePreserving b).measure_preimage measurableSet_Wcone.nullMeasurableSet]
  congr 1
  ext u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_ball_zero_iff, Set.mem_preimage, Wcone,
    coords_norm]
  rw [coords_fst]
  have : ‖u‖ < 1 ↔ ‖u‖ ^ 2 < 1 := by
    rw [sq_lt_one_iff₀ (norm_nonneg u)]
  rw [this]
  tauto

theorem measure_Z_of
    (hQ : ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫_ℝ = 0 →
      ballMeasure {u : E | t0 * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ t0 * ‖u‖ ^ 2 < ⟪u, b⟫_ℝ ^ 2}
        ≤ ENNReal.ofReal Q0)
    (a b c : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) :
    ballMeasure {u : E | ⟪u, a⟫_ℝ ^ 2 ≤ t0 * ‖u‖ ^ 2 ∧ ⟪u, b⟫_ℝ ^ 2 ≤ t0 * ‖u‖ ^ 2 ∧
      ⟪u, c⟫_ℝ ^ 2 ≤ t0 * ‖u‖ ^ 2} ≤ ENNReal.ofReal Z0 := by
  set A : E → Set E := fun v => {u : E | t0 * ‖u‖ ^ 2 < ⟪u, v⟫_ℝ ^ 2} with hA
  have hmA : ∀ v, MeasurableSet (A v) := measurableSet_cone
  have hQ0 : 0 ≤ Q0 := by unfold Q0; positivity
  have hcone : ∀ v : E, ‖v‖ = 1 →
      ballMeasure.real (A v) = 4 / 3 * Real.pi * (1 - Real.sqrt t0) := by
    intro v hv
    rw [Measure.real, measure_cone v hv, ENNReal.toReal_ofReal]
    have := sqrt_t0_lt
    have := Real.pi_pos
    nlinarith
  have hpair : ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → ⟪v, w⟫_ℝ = 0 →
      ballMeasure.real (A v ∩ A w) ≤ Q0 := by
    intro v w hv hw hvw
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal hQ0 (hQ v w hv hw hvw)
  have huniv : ballMeasure.real Set.univ = 4 / 3 * Real.pi := by
    rw [Measure.real, ballMeasure_univ, ENNReal.toReal_ofReal (by positivity)]
  have hset : {u : E | ⟪u, a⟫_ℝ ^ 2 ≤ t0 * ‖u‖ ^ 2 ∧ ⟪u, b⟫_ℝ ^ 2 ≤ t0 * ‖u‖ ^ 2 ∧
      ⟪u, c⟫_ℝ ^ 2 ≤ t0 * ‖u‖ ^ 2} = (A a ∪ A b ∪ A c)ᶜ := by
    ext u
    simp only [hA, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or, not_lt, and_assoc]
  rw [hset, ← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [measureReal_compl (((hmA a).union (hmA b)).union (hmA c)), huniv]
  have e1 := measureReal_union_add_inter (μ := ballMeasure) (s := A a) (hmA b)
  have e2 := measureReal_union_add_inter (μ := ballMeasure) (s := A a ∪ A b) (hmA c)
  have e3 : ballMeasure.real ((A a ∪ A b) ∩ A c)
      ≤ ballMeasure.real (A a ∩ A c) + ballMeasure.real (A b ∩ A c) := by
    rw [Set.union_inter_distrib_right]
    exact measureReal_union_le _ _
  have := hcone a ha
  have := hcone b hb
  have := hcone c hc
  have := hpair a b ha hb hab
  have := hpair a c ha hc hac
  have := hpair b c hb hc hbc
  unfold Z0
  linarith

end TenBases

