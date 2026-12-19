import TenBases.ConeBound

/-!
`ConeBound.lean` for an arbitrary threshold `0 < t < 1`: the volume of the double cone
`{u : t ‖u‖² < ⟪u,a⟫²}` in the unit ball is `(4π/3)(1 - √t)`, and the bound for the
"all three small" event by Bonferroni.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace TenBases

namespace ConeGen

/-- area/π of the slice of the cone at height `x` -/
noncomputable def g (t x : ℝ) : ℝ := max (min (1 - x ^ 2) ((1 - t) / t * x ^ 2)) 0

theorem g_cont (t : ℝ) : Continuous (g t) := by unfold g; fun_prop

theorem g_nonneg (t x : ℝ) : 0 ≤ g t x := le_max_right _ _

theorem g_eq_indicator (t : ℝ) : g t = Set.indicator (Set.Ioc (-1) 1) (g t) := by
  funext x
  by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
  · simp [hx]
  · rw [Set.indicator_of_notMem hx]
    have : 1 - x ^ 2 ≤ 0 := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h <;> nlinarith
    exact max_eq_right ((min_le_left _ _).trans this)

theorem g_integrable (t : ℝ) : Integrable (g t) := by
  rw [g_eq_indicator, integrable_indicator_iff measurableSet_Ioc]
  exact (g_cont t).integrableOn_Ioc

theorem integral_g (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ x, g t x = 4 / 3 * (1 - Real.sqrt t) := by
  have hc0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hc1 : Real.sqrt t < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using ht1
  have hcc : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  set c := Real.sqrt t with hc
  have hst : (1 - t) / t * t = 1 - t := div_mul_cancel₀ _ ht0.ne'
  have hs0 : 0 < (1 - t) / t := div_pos (by linarith) ht0
  set s := (1 - t) / t with hs
  have hg : ∀ x, g t x = max (min (1 - x ^ 2) (s * x ^ 2)) 0 := fun x => rfl
  rw [g_eq_indicator, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hi : ∀ a b : ℝ, IntervalIntegrable (g t) volume a b :=
    fun a b => (g_cont t).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-c)) (hi (-c) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-c) c) (hi c 1)]
  have big : ∀ x : ℝ, t ≤ x ^ 2 → x ^ 2 ≤ 1 → g t x = 1 - x ^ 2 := by
    intro x hx2 hx1
    have : s * t ≤ s * x ^ 2 := mul_le_mul_of_nonneg_left hx2 hs0.le
    rw [hg, min_eq_left (by linarith), max_eq_left (by linarith)]
  have small : ∀ x : ℝ, x ^ 2 ≤ t → g t x = s * x ^ 2 := by
    intro x hx2
    have : s * x ^ 2 ≤ s * t := mul_le_mul_of_nonneg_left hx2 hs0.le
    rw [hg, min_eq_right (by linarith), max_eq_left (by positivity)]
  have e1 : ∫ x in (-1)..(-c), g t x = ∫ x in (-1)..(-c), (1 - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact big x (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2])
  have e2 : ∫ x in (-c)..c, g t x = ∫ x in (-c)..c, (s * x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact small x (by nlinarith [hx.1, hx.2])
  have e3 : ∫ x in c..1, g t x = ∫ x in c..1, (1 - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact big x (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2])
  rw [e1, e2, e3]
  have hs' : ∀ a b : ℝ, ∫ x in a..b, (1 - x ^ 2) = (b - a) - (b ^ 3 - a ^ 3) / 3 := by
    intro a b
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _), integral_pow]
    simp
    norm_num
  rw [hs', hs', intervalIntegral.integral_const_mul, integral_pow]
  have h3 : c ^ 3 = t * c := by rw [pow_succ, hcc]
  linear_combination (2 / 3 + 2 * s / 3) * h3 + (2 * c / 3) * hst

/-- The cone in the unit ball, in coordinates `ℝ × ℝ²` (first coordinate along the axis). -/
def Wc (t : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ t * (p.1 ^ 2 + ‖p.2‖ ^ 2) < p.1 ^ 2}

theorem measurableSet_Wc (t : ℝ) : MeasurableSet (Wc t) := by
  have h1 : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 2) |
      t * (p.1 ^ 2 + ‖p.2‖ ^ 2) < p.1 ^ 2} := isOpen_lt (by fun_prop) (by fun_prop)
  exact (h1.inter h2).measurableSet

theorem slice_Wc (t : ℝ) (ht0 : 0 < t) (x : ℝ) :
    Prod.mk x ⁻¹' Wc t = Metric.ball 0 (Real.sqrt (min (1 - x ^ 2) ((1 - t) / t * x ^ 2))) := by
  ext y
  have e : (1 - t) / t * x ^ 2 = ((1 - t) * x ^ 2) / t := by ring
  simp only [Set.mem_preimage, Wc, Set.mem_ofPred_eq, mem_ball_zero_iff,
    Real.lt_sqrt (norm_nonneg y), lt_min_iff, e, lt_div_iff₀ ht0]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem volume_Wc (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    volume (Wc t) = ENNReal.ofReal (4 / 3 * Real.pi * (1 - Real.sqrt t)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_Wc t)]
  have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' Wc t)
      = ENNReal.ofReal (g t x) * ENNReal.ofReal Real.pi := by
    intro x
    rw [slice_Wc t ht0, EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    congr 2
    unfold g
    rcases le_total 0 (min (1 - x ^ 2) ((1 - t) / t * x ^ 2)) with h | h
    · rw [Real.sq_sqrt h, max_eq_left h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h]; simp
  simp_rw [this]
  have hc1 : Real.sqrt t < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using ht1
  have hpos : 0 ≤ 4 / 3 * (1 - Real.sqrt t) := by linarith
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (g_integrable t)
      (Filter.Eventually.of_forall (g_nonneg t)),
    integral_g t ht0 ht1, ← ENNReal.ofReal_mul hpos]
  congr 1; ring

theorem measurableSet_coneT (t : ℝ) (a : E) :
    MeasurableSet {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2} :=
  (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

end ConeGen

open ConeGen

/-- hat-box: the double cone around a unit vector, any threshold -/
theorem measure_cone_gen (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a : E) (ha : ‖a‖ = 1) :
    ballMeasure {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2}
      = ENNReal.ofReal (4 / 3 * Real.pi * (1 - Real.sqrt t)) := by
  obtain ⟨b, rfl⟩ := exists_basis a ha
  rw [ballMeasure, Measure.restrict_apply (measurableSet_coneT _ _), ← volume_Wc t ht0 ht1,
    ← (coords_measurePreserving b).measure_preimage (measurableSet_Wc t).nullMeasurableSet]
  congr 1
  ext u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_ball_zero_iff, Set.mem_preimage, Wc,
    coords_norm]
  rw [coords_fst]
  have : ‖u‖ < 1 ↔ ‖u‖ ^ 2 < 1 := by
    rw [sq_lt_one_iff₀ (norm_nonneg u)]
  rw [this]
  tauto

theorem measure_Z_gen (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hQ : ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫_ℝ = 0 →
      ballMeasure {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ t * ‖u‖ ^ 2 < ⟪u, b⟫_ℝ ^ 2}
        ≤ ENNReal.ofReal Q)
    (a b c : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) :
    ballMeasure {u : E | ⟪u, a⟫_ℝ ^ 2 ≤ t * ‖u‖ ^ 2 ∧ ⟪u, b⟫_ℝ ^ 2 ≤ t * ‖u‖ ^ 2 ∧
      ⟪u, c⟫_ℝ ^ 2 ≤ t * ‖u‖ ^ 2}
      ≤ ENNReal.ofReal (4 / 3 * Real.pi * (3 * Real.sqrt t - 2) + 3 * Q) := by
  set A : E → Set E := fun v => {u : E | t * ‖u‖ ^ 2 < ⟪u, v⟫_ℝ ^ 2} with hA
  have hmA : ∀ v, MeasurableSet (A v) := measurableSet_coneT t
  have hc1 : Real.sqrt t < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using ht1
  have hcone : ∀ v : E, ‖v‖ = 1 →
      ballMeasure.real (A v) = 4 / 3 * Real.pi * (1 - Real.sqrt t) := by
    intro v hv
    rw [Measure.real, measure_cone_gen t ht0 ht1 v hv, ENNReal.toReal_ofReal]
    have := Real.pi_pos
    nlinarith
  have hpair : ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → ⟪v, w⟫_ℝ = 0 →
      ballMeasure.real (A v ∩ A w) ≤ Q := by
    intro v w hv hw hvw
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal hQ0 (hQ v w hv hw hvw)
  have huniv : ballMeasure.real Set.univ = 4 / 3 * Real.pi := by
    rw [Measure.real, ballMeasure_univ, ENNReal.toReal_ofReal (by positivity)]
  have hset : {u : E | ⟪u, a⟫_ℝ ^ 2 ≤ t * ‖u‖ ^ 2 ∧ ⟪u, b⟫_ℝ ^ 2 ≤ t * ‖u‖ ^ 2 ∧
      ⟪u, c⟫_ℝ ^ 2 ≤ t * ‖u‖ ^ 2} = (A a ∪ A b ∪ A c)ᶜ := by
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
  linarith

end TenBases

