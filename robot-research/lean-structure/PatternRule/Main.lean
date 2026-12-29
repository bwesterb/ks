import PatternRule.Statement

/-!
# The pattern rule: proofs of the plain theorems

`core`: an inequality that holds for every assignment `D p` can be averaged.
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace PatternRule

open TriangleRules StarBases

/-! ### Averaging -/

section Core
variable {V Ω ι : Type*} [Finite V] [MeasurableSpace Ω]

lemma measurable_weight {D : Ω → Set V} (hD : ∀ v, MeasurableSet {p | v ∈ D p}) (w : Set V → ℝ) :
    Measurable fun p => w (D p) := by
  have h : @Measurable Ω (Set V) _ ⊤ D := by
    refine @measurable_to_countable' (Set V) Ω ⊤ _ _ D fun S => ?_
    have : D ⁻¹' {S} = ⋂ v, {p | v ∈ D p ↔ v ∈ S} := by
      ext p; simp [Set.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun v => ?_
    by_cases hv : v ∈ S
    · simpa [hv] using hD v
    · simp only [hv, iff_false]; exact (hD v).compl
  exact (@measurable_from_top _ _ _ w).comp h

lemma integrable_weight (μ : Measure Ω) [IsFiniteMeasure μ] {D : Ω → Set V}
    (hD : ∀ v, MeasurableSet {p | v ∈ D p}) (w : Set V → ℝ) :
    Integrable (fun p => w (D p)) μ := by
  have := Fintype.ofFinite (Set V)
  refine Integrable.of_bound (measurable_weight hD w).aestronglyMeasurable (∑ S, |w S|)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun S => |w S|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- **The core of the rule.**  `D p` any measurable choice of a set of vertices, `μ` any probability
measure: a lower bound `c` for a sum of functions of `D p` that holds almost everywhere holds for
the sum of the averages. -/
theorem core (μ : Measure Ω) [IsProbabilityMeasure μ] {D : Ω → Set V}
    (hD : ∀ v, MeasurableSet {p | v ∈ D p}) (s : Finset ι) (w : ι → Set V → ℝ) (c : ℝ)
    (h : ∀ᵐ p ∂μ, c ≤ ∑ i ∈ s, w i (D p)) : c ≤ ∑ i ∈ s, ∫ p, w i (D p) ∂μ := by
  rw [← integral_finsetSum s fun i _ => integrable_weight μ hD (w i)]
  calc c = ∫ _, c ∂μ := by simp
    _ ≤ _ := integral_mono_ae (integrable_const c)
      (integrable_finsetSum s fun i _ => integrable_weight μ hD (w i)) h

end Core

/-- **First version**: any probability measure and any measurable choice of an independent set. -/
theorem pattern_rule_measure {V Ω : Type} [Finite V] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : SimpleGraph V) (T : Finset (Finset V))
    (φ : Finset V → Set V → ℝ) (hφ : Star G T φ) (D : Ω → Set V)
    (hD : ∀ v, MeasurableSet {p | v ∈ D p}) (hI : ∀ᵐ p ∂μ, Indep G (D p)) :
    1 ≤ ∑ t ∈ T, ∫ p in {p | Misses t (D p)}, φ t (D p ∩ outside G t) ∂μ := by
  have hm : ∀ t : Finset V, MeasurableSet {p | Misses t (D p)} := by
    intro t
    have : {p | Misses t (D p)} = ⋂ v ∈ t, {p | v ∈ D p}ᶜ := by ext p; simp [Misses]
    rw [this]
    exact Finset.measurableSet_biInter t fun v _ => (hD v).compl
  have h := core μ hD T (fun t S => if Misses t S then φ t (S ∩ outside G t) else 0) 1
    (hI.mono fun p hp => by rw [← Finset.sum_filter]; exact hφ _ hp)
  refine h.trans_eq (Finset.sum_congr rfl fun t _ => ?_)
  rw [← integral_indicator (hm t)]
  rfl

/-! ### The uniform measure on directions -/

instance : IsProbabilityMeasure dir := ⟨by
  have h : ENNReal.ofReal (4 / 3 * Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact ball_pos
  rw [dir, Measure.smul_apply, TenBases.ballMeasure_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h ENNReal.ofReal_ne_top]⟩

/-- `dir` is the share used in `lean-structure/StarBases`. -/
lemma dir_real (A : Set E) : dir.real A = sh A := by
  unfold dir sh
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ENNReal.toReal_ofReal ball_pos.le,
    div_eq_inv_mul (TenBases.ballMeasure.real A)]

lemma indep_capSet {V : Type} {G : SimpleGraph V} {x : V → E} (hx : IsPosition G x) (p : E) :
    Indep G (capSet x p) := fun v hv w hw h =>
  near_not_orth (hx.ne_zero v) (hx.ne_zero w) hv hw (hx.orth v w h)

lemma measurable_capSet {V : Type} (x : V → E) (v : V) : MeasurableSet {p | v ∈ capSet x p} :=
  measurableSet_cap (x v)

/-- The rule for the circles of 45 degrees and any probability measure on directions. -/
theorem pattern_rule_dir {V : Type} [Finite V] (μ : Measure E) [IsProbabilityMeasure μ]
    (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (φ : Finset V → Set V → ℝ)
    (hx : IsPosition G x) (hφ : Star G T φ) :
    1 ≤ ∑ t ∈ T, ∫ p in {p | Misses t (capSet x p)}, φ t (capSet x p ∩ outside G t) ∂μ :=
  pattern_rule_measure μ G T φ hφ (capSet x) (measurable_capSet x)
    (Filter.Eventually.of_forall (indep_capSet hx))

theorem pattern_rule_graph : GraphRule := fun G T x φ hx hφ => pattern_rule_dir dir G T x φ hx hφ

lemma isPosition_orthGraph {V : Type} {x : V → E} (h : ∀ v, x v ≠ 0) :
    IsPosition (orthGraph x) x := ⟨h, fun _ _ h => h.2⟩

theorem pattern_rule : SystemRule := fun x φ hx hφ =>
  pattern_rule_graph _ _ x φ (isPosition_orthGraph hx.ne_zero) hφ

/-! ### Monotonicity -/

lemma IsPosition.local {V : Type} {G : SimpleGraph V} {x : V → E} (h : IsPosition G x)
    (t : Finset V) : IsLocalPosition G t x := ⟨fun v _ => h.ne_zero v, fun v w _ _ => h.orth v w⟩

theorem excluded : Excluded := by
  rintro V _ G T φ ⟨hφ, z, hz, hb⟩ ⟨x, hx⟩
  have h1 := pattern_rule_graph G T x φ hx hφ
  have h2 := Finset.sum_le_sum fun t ht => hb t ht x (hx.local t)
  linarith

lemma outside_mono {V : Type} {G G' : SimpleGraph V} (h : G ≤ G') (t : Finset V) :
    outside G t ⊆ outside G' t := fun _ hv => ⟨hv.1, hv.2.imp fun _ ha => ⟨ha.1, h ha.2⟩⟩

theorem more_right_angles : MoreRightAngles := by
  rintro V _ G G' T T' φ hG hT ⟨hφ, z, hz, hb⟩
  have key : ∀ (t : Finset V) (D : Set V), D ∩ outside G' t ∩ outside G t = D ∩ outside G t :=
    fun t D => by
      rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right (outside_mono hG t)]
  refine ⟨fun D hD => ?_, fun t => if t ∈ T then z t else 0, ?_, fun t _ x hx => ?_⟩
  · refine (hφ D fun v hv w hw h => hD v hv w hw (hG h)).trans_eq ?_
    simp only [key]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_subset hT]
    · exact Finset.sum_congr rfl fun t ht => by simp [ht]
    · intro t _ ht; simp [ht]
  · rwa [Finset.sum_ite_mem, Finset.inter_eq_right.2 hT]
  · by_cases ht : t ∈ T
    · simp only [average, ite_eq_left ht, key]
      exact hb t ht x ⟨fun v hv => hx.ne_zero v (hv.imp_right fun h => outside_mono hG t h),
        fun v w hv hw h => hx.orth v w (hv.imp_right fun h => outside_mono hG t h)
          (hw.imp_right fun h => outside_mono hG t h) (hG h)⟩
    · simp [average, ht]

end PatternRule
