import TakeOver.Numbers

/-!
# The take-over theorem: general forms

1. `procedure` (in `Main.lean`): any graph, any finite list of finite sets, any order with ties, no
   hypothesis on colourings; the conclusion holds for every base that the final set misses.
2. `many_mistakes`: if every set without joined vertices misses at least `m` bases, the shares add
   up to at least `m`.
3. `theorem_A`, `theorem_B`, `groups_cover` (in `Main.lean`): real inner product spaces of any
   finite dimension, full or partial bases of any size, overlapping groups.
4. `levels_value`: Theorem 4.  `two_sided` (in `Proofs.lean`): the bound without a graph, with
   a price for the constant that depends on the base.
5. `lp_value_ge_one`: in 3-space `VALUE ≥ 1` with the proved numbers.
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace TakeOver

open TriangleRules StarBases PatternRule

section Space
variable {V : Type} [Finite V] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] {G : SimpleGraph V} {x : V → H}

omit [MeasurableSpace H] [BorelSpace H] in
lemma continuous_share (v : H) : Continuous fun p => share p v := by
  unfold share; fun_prop

lemma measurable_event (T : Finset (Finset V)) (t : Finset V) :
    MeasurableSet (Event G T x t) := by
  have e : Event G T x t = ⋂ v ∈ t, ({p | 2 * share p (x v) ≤ ‖p‖ ^ 2} ∩
      ⋃ u, ⋃ _ : Counts G T t v u, {p | share p (x v) < share p (x u)}) := by
    ext p; simp [Event]
  rw [e]
  refine Finset.measurableSet_biInter t fun v _ => MeasurableSet.inter ?_ ?_
  · exact (isClosed_le (continuous_const.mul (continuous_share _)) (by fun_prop)).measurableSet
  · exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ =>
      (isOpen_lt (continuous_share _) (continuous_share _)).measurableSet

variable [FiniteDimensional ℝ H]

/-- If every set without joined vertices misses at least `m` bases, the shares of the events add up
to at least `m`.  (`m = 1`: Theorem A.) -/
theorem many_mistakes (μ : Measure H) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hx : Position G x) (T : Finset (Finset V)) (m : ℕ)
    (hm : ∀ D : Set V, Indep G D → m ≤ (failing T D).card) :
    (m : ℝ) ≤ ∑ t ∈ T, μ.real (Event G T x t) := by
  have I : ∀ t ∈ T, Integrable ((Event G T x t).indicator fun _ => (1 : ℝ)) μ := fun t _ =>
    (integrable_const 1).indicator (measurable_event T t)
  have h : ∀ᵐ p ∂μ, (m : ℝ) ≤ ∑ t ∈ T, (Event G T x t).indicator (fun _ => (1 : ℝ)) p := by
    filter_upwards [hμ.ae_le (procedure_ae hx T)] with p ⟨D, hD, h⟩
    calc (m : ℝ) ≤ (failing T D).card := by exact_mod_cast hm D hD
      _ = ∑ t ∈ failing T D, (Event G T x t).indicator (fun _ => (1 : ℝ)) p := by
        have e : ∀ t ∈ failing T D, (Event G T x t).indicator (fun _ => (1 : ℝ)) p = 1 :=
          fun t ht => Set.indicator_of_mem
            (h t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2) _
        rw [Finset.sum_congr rfl e]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) p
  have h2 := integral_mono_ae (integrable_const (m : ℝ)) (integrable_finsetSum T I) h
  rw [integral_finsetSum T I] at h2
  simpa [integral_indicator (measurable_event T _)] using h2

end Space

section Weights
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

/-- **Theorem 4**: `VALUE ≤ |T| g / (r+1) + (r/(r+1)) ∑ cost (c t)`. -/
theorem levels_value {g k h : ℝ} (hg : 0 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hG : GraphUncolourable G T) (c : Finset V → Weights V) (r : ℕ)
    (h0 : ∀ t ∈ T, (c t).NonNeg)
    (hc : ∀ D : Set V, Indep G D → (failing T D).card ≤ r →
      1 ≤ ∑ t ∈ failing T D, pay G t (c t) D) :
    value g k h G T ≤ T.card * g / (r + 1) + r / (r + 1) * ∑ t ∈ T, cost g k h G t (c t) := by
  have key : value g k h G T ≤ ∑ t ∈ T, cost g k h G t ((c t).mix (1 / (r + 1))) := by
    unfold value
    refine csInf_le ⟨0, ?_⟩ ⟨_, levels_valid hG c r h0 hc, rfl⟩
    rintro _ ⟨w, hw, rfl⟩
    exact Finset.sum_nonneg fun t ht => cost_nonneg hg hk hh (hw.1 t ht) t
  refine key.trans_eq ?_
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  simp only [cost_mix, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

lemma kap_pos : 0 ≤ kap := by
  rw [kap_eq]; linarith [c45_gt]

/-- In 3-space the least cost with the numbers proved in Lean is at least 1. -/
theorem lp_value_ge_one {x : V → E} (hx : IsPosition G x) (hG : GraphUncolourable G T)
    (hT : ∀ t ∈ T, G.IsNClique 3 t) : 1 ≤ value g kap (g / 4) G T := by
  refine le_csInf ⟨_, fun _ => ⟨1, fun _ => 0, fun _ _ => 0⟩, ⟨fun _ _ => ⟨zero_le_one,
    fun _ => le_rfl, fun _ _ => le_rfl⟩, fun D hD => ?_⟩, rfl⟩ ?_
  · simp only [pay, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (failing_nonempty hG hD).card_pos
  · rintro _ ⟨w, hw, rfl⟩
    exact cost_ge_one hx hT hw

/-- So in 3-space `∑ L_t ≥ 2 - |T| g`. -/
theorem sum_least_ge {x : V → E} (hx : IsPosition G x) (hG : GraphUncolourable G T)
    (hT : ∀ t ∈ T, G.IsNClique 3 t) : 2 - T.card * g ≤ ∑ t ∈ T, least g kap (g / 4) G T t := by
  have hg : 0 ≤ g := by linarith [g_bounds.1]
  linarith [lp_value_ge_one hx hG hT, (three_numbers (h := g / 4) hg kap_pos (by linarith) hG).2]

end Weights

end TakeOver
