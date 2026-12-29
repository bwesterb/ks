import CapRule.Statement

/-! # The cap rule: proofs -/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace CapRule

open TriangleRules StarBases PatternRule

/-- The core: an inequality between functions of `D p` can be integrated. -/
theorem core_inside {V Ω ι : Type*} [Finite V] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {D : Ω → Set V} (hD : ∀ v, MeasurableSet {p | v ∈ D p}) (s : Finset ι)
    (f : Set V → ℝ) (w : ι → Set V → ℝ) (h : ∀ᵐ p ∂μ, f (D p) ≤ ∑ i ∈ s, w i (D p)) :
    ∫ p, f (D p) ∂μ ≤ ∑ i ∈ s, ∫ p, w i (D p) ∂μ := by
  rw [← integral_finsetSum s fun i _ => integrable_weight μ hD (w i)]
  exact integral_mono_ae (integrable_weight μ hD f)
    (integrable_finsetSum s fun i _ => integrable_weight μ hD (w i)) h

lemma measurable_event {V Ω : Type*} [Finite V] [MeasurableSpace Ω] {D : Ω → Set V}
    (hD : ∀ v, MeasurableSet {p | v ∈ D p}) (F : Set (Set V)) : MeasurableSet {p | D p ∈ F} := by
  have h := measurable_weight hD (F.indicator fun _ => 1)
  have e : {p | D p ∈ F} = (fun p => F.indicator (fun _ => (1:ℝ)) (D p)) ⁻¹' {1} := by
    ext p; by_cases hp : D p ∈ F <;> simp [hp]
  rw [e]; exact h (measurableSet_singleton _)

lemma integral_event {V Ω : Type*} [Finite V] [MeasurableSpace Ω] (μ : Measure Ω)
    {D : Ω → Set V} (hD : ∀ v, MeasurableSet {p | v ∈ D p}) (F : Set (Set V)) (y : ℝ) :
    ∫ p, (if D p ∈ F then y else 0) ∂μ = y * μ.real {p | D p ∈ F} := by
  have e : (fun p => if D p ∈ F then y else 0) = {p | D p ∈ F}.indicator fun _ => y := by
    ext p; rw [Set.indicator_apply]; rfl
  rw [e, integral_indicator (measurable_event hD F), setIntegral_const, smul_eq_mul, mul_comm]

/-- **Theorem R for any finite measure and any measurable choice of a set `D p`** without two joined
vertices (almost everywhere). -/
theorem rule_inside_measure {V Ω ι : Type*} [Finite V] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {D : Ω → Set V} (hD : ∀ v, MeasurableSet {p | v ∈ D p})
    (P : Set V → Prop) (hP : ∀ᵐ p ∂μ, P (D p)) (A : Set (Set V)) (S : Finset ι)
    (F : ι → Set (Set V)) (y u : ι → ℝ) (hy : ∀ i ∈ S, 0 ≤ y i)
    (hu : ∀ i ∈ S, μ.real {p | D p ∈ F i} ≤ u i)
    (h : ∀ X, P X → X ∈ A → 1 ≤ ∑ i ∈ S with X ∈ F i, y i) :
    μ.real {p | D p ∈ A} ≤ ∑ i ∈ S, y i * u i := by
  have h1 := core_inside μ hD S (fun X => if X ∈ A then 1 else 0)
    (fun i X => if X ∈ F i then y i else 0) (hP.mono fun p hp => by
      rw [← Finset.sum_filter]
      by_cases hA : D p ∈ A
      · simpa [hA] using h _ hp hA
      · simp only [hA, ite_false]
        exact Finset.sum_nonneg fun i hi => hy i (Finset.mem_filter.1 hi).1)
  simp only [integral_event μ hD, one_mul] at h1
  exact h1.trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (hy i hi))

theorem rule_inside : InsideRule := fun G x A S F y u _ hx hy hu hl h =>
  hl.trans (rule_inside_measure dir (measurable_capSet x) (Indep G)
    (Filter.Eventually.of_forall (indep_capSet hx)) A S F y u hy hu h)

lemma c_eq : c = 1 - c45 := by
  unfold c c45; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]

theorem cap_share : CapShare := fun v hv => by
  rw [dir_real, c_eq]; exact sh_cap hv

lemma measurable_misses {V : Type} [Finite V] (x : V → E) (t : Finset V) :
    MeasurableSet {p | Misses t (capSet x p)} :=
  measurable_event (measurable_capSet x) {D | Misses t D}

/-- The cap rule for every finite measure on directions: the mass of the cap of `v` is at most the sum
of the integrals over it. -/
theorem cap_rule_measure {V : Type} [Finite V] (μ : Measure E) [IsFiniteMeasure μ]
    (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) (φ : Finset V → Set V → ℝ)
    (hx : IsPosition G x) (hφ : StarAt G T v φ) : μ.real {p | Near p (x v)} ≤
      ∑ t ∈ T, ∫ p in {p | Near p (x v) ∧ Misses t (capSet x p)}, φ t (capSet x p) ∂μ := by
  have h1 := core_inside μ (measurable_capSet x) T (fun D => if D ∈ {D | v ∈ D} then 1 else 0)
    (fun t D => if v ∈ D ∧ Misses t D then φ t D else 0) (Filter.Eventually.of_forall fun p => by
      by_cases hv : v ∈ capSet x p
      · simp only [Set.mem_ofPred_eq, hv, ite_true, true_and]
        rw [← Finset.sum_filter]; exact hφ _ (indep_capSet hx p) hv
      · simp [hv])
  rw [integral_event μ (measurable_capSet x), one_mul] at h1
  refine h1.trans_eq (Finset.sum_congr rfl fun t _ => ?_)
  have m : MeasurableSet {p | Near p (x v) ∧ Misses t (capSet x p)} :=
    (measurableSet_cap (x v)).inter (measurable_misses x t)
  rw [← integral_indicator m]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ {p | Near p (x v) ∧ Misses t (capSet x p)}
  · rw [Set.indicator_of_mem hp]; exact ite_eq_left hp
  · rw [Set.indicator_of_notMem hp]; exact ite_eq_right hp

theorem cap_rule : CapRuleTheorem := fun G T x v φ hx hφ =>
  (cap_share (x v) (hx.ne_zero v)).symm.le.trans (cap_rule_measure dir G T x v φ hx hφ)

theorem cap_rule_all : CapRuleAll := fun G T x v φ hx h0 hφ =>
  (cap_rule G T x v φ hx hφ).trans (Finset.sum_le_sum fun t ht => by
    have hi : Integrable (fun p => φ t (capSet x p)) dir :=
      integrable_weight dir (measurable_capSet x) (φ t)
    refine setIntegral_mono_set hi.integrableOn
      (Filter.Eventually.of_forall fun p => h0 t ht _) ?_
    exact Filter.Eventually.of_forall fun p hp => hp.2)

/-- **The cap rule for a Kochen-Specker system.** -/
theorem ks_cap_rule {V : Type} [Fintype V] (x : V → E) (h : IsKS x) (v : V)
    (φ : Finset V → Set V → ℝ) (hφ : StarAt (orthGraph x) ((orthGraph x).cliqueFinset 3) v φ) :
    c ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3, averageAt x v φ t :=
  cap_rule _ _ x v φ (isPosition_orthGraph h.ne_zero) hφ

/-! ### Three numbers -/

/-- The share of the directions at which a charge is paid. -/
lemma paid_share {V : Type} {G : SimpleGraph V} {x : V → E} (hx : IsPosition G x) {k h : ℝ}
    (hn : Numbers k h) (r : Charge V) (hr : r.Fits G) :
    dir.real {p | r.Paid (capSet x p)} ≤ num k h r.seen := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hr
  have n := hx.ne_zero
  have o := hx.orth
  rw [dir_real]
  obtain ⟨_, a, b, d, seen⟩ := r
  cases seen with
  | all =>
    exact (sh_mono (B := gap (x a) (x b) (x d)) fun u hu => ⟨hu.1, hu.2.1, hu.2.2.1⟩).trans
      (sh_gap (n _) (n _) (n _) (o _ _ h1) (o _ _ h2) (o _ _ h3)).le
  | one v =>
    exact (sh_mono (B := gap (x a) (x b) (x d) ∩ cap (x v)) fun u hu =>
      ⟨⟨hu.1, hu.2.1, hu.2.2.1⟩, hu.2.2.2⟩).trans
      (hn.one _ _ _ _ (n _) (n _) (n _) (n _) (o _ _ h1) (o _ _ h2) (o _ _ h3) (o _ _ h4.symm))
  | two v w =>
    exact (sh_mono (B := gap (x d) (x a) (x b) ∩ cap (x v) ∩ cap (x w)) fun u hu =>
      ⟨⟨⟨hu.2.2.1, hu.1, hu.2.1⟩, hu.2.2.2.1⟩, hu.2.2.2.2⟩).trans
      (hn.two _ _ _ _ _ (n _) (n _) (n _) (n _) (n _) (o _ _ h2.symm) (o _ _ h3.symm) (o _ _ h1)
        (o _ _ h4.1.symm) (o _ _ h4.2.symm))

theorem cap_charges : CapCharges := by
  rintro V ι _ _ G v R k h hn hR hC ⟨x, hx⟩
  refine rule_inside G x {D | v ∈ D} Finset.univ (fun i => {D | (R i).Paid D}) (fun i => (R i).c)
    (fun i => num k h (R i).seen) c hx (fun i _ => (hR i).1) (fun i _ => paid_share hx hn _ (hR i))
    (cap_share _ (hx.ne_zero v)).symm.le fun D hD hv => ?_
  rw [Finset.sum_filter]; exact hC D hD hv

end CapRule
