import CapRule.Main

/-!
# The take-over theorem inside a cap

The events of Theorem A of `TakeOver`, restricted to any set `B` of directions, have shares that add up
to at least the share of `B`.  For `B` = the cap of a ray `v` the bases through `v` contribute nothing,
so the bases that miss `v` have shares `≥ c` together.
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace CapRule

open TriangleRules StarBases PatternRule TakeOver

section General
variable {V : Type} [Finite V] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {G : SimpleGraph V} {x : V → H}

/-- **Inside any set `B` of directions**, in any dimension.  `γ i`: groups of bases (they may overlap)
that together contain every base whose event meets `B`.  The shares of the unions of the events,
restricted to `B`, add up to at least the share of `B`. -/
theorem take_over_inside (μ : Measure H) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hx : Position G x) (T : Finset (Finset V)) (hG : GraphUncolourable G T) (B : Set H)
    {ι : Type*} (I : Finset ι) (γ : ι → Finset (Finset V))
    (hγ : ∀ t ∈ T, (Event G T x t ∩ B).Nonempty → ∃ i ∈ I, t ∈ γ i) :
    μ.real B ≤ ∑ i ∈ I, μ.real (⋃ t ∈ γ i, Event G T x t ∩ B) := by
  have h : B ≤ᵐ[μ] ⋃ i ∈ I, ⋃ t ∈ γ i, Event G T x t ∩ B := by
    filter_upwards [hμ.ae_le (take_over_ae hx T hG)] with p ⟨t, ht, hp⟩ hB
    obtain ⟨i, hi, hti⟩ := hγ t ht ⟨p, hp, hB⟩
    exact Set.mem_biUnion hi (Set.mem_biUnion hti ⟨hp, hB⟩)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)).trans
    (measureReal_biUnion_finset_le I _)

/-- **Item 3 in any dimension**: near a ray `v` only the bases that miss `v` count. -/
theorem take_over_cap (μ : Measure H) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hx : Position G x) (T : Finset (Finset V)) (hG : GraphUncolourable G T) (v : V) :
    μ.real {p | ‖p‖ ^ 2 < 2 * share p (x v)} ≤
      ∑ t ∈ T with v ∉ t, μ.real (Event G T x t ∩ {p | ‖p‖ ^ 2 < 2 * share p (x v)}) := by
  simpa using take_over_inside μ hμ hx T hG {p | ‖p‖ ^ 2 < 2 * share p (x v)}
    (T.filter (v ∉ ·)) (fun t => {t}) fun t ht ⟨p, hp, hB⟩ => ⟨t, Finset.mem_filter.2
      ⟨ht, fun hv => absurd (hp v hv).1 (not_le.2 hB)⟩, by simp⟩

end General

/-- **Item 3.**  A position of an uncolourable graph in 3-space, any ray `v`: the events of the bases
that miss `v`, restricted to the directions within 45 degrees of `v`, have shares that add up to at
least `c`. -/
theorem cap_take_over {V : Type} [Finite V] {G : SimpleGraph V} {x : V → E} (hx : Position G x)
    (T : Finset (Finset V)) (hG : GraphUncolourable G T) (v : V) :
    c ≤ ∑ t ∈ T with v ∉ t, dir.real (Event G T x t ∩ {p | Near p (x v)}) := by
  have e : {p : E | Near p (x v)} = {p | ‖p‖ ^ 2 < 2 * share p (x v)} := by
    ext p; have := not_near_iff (p := p) (hx.ne_zero v)
    simp only [Set.mem_ofPred_eq]; rw [← not_le, ← this, not_not]
  have h := take_over_cap dir dir_ac hx T hG v
  rw [← e, cap_share _ (hx.ne_zero v)] at h
  exact h

/-- Item 3 with the sum over all bases, as in the text. -/
theorem cap_take_over_all {V : Type} [Finite V] {G : SimpleGraph V} {x : V → E}
    (hx : Position G x) (T : Finset (Finset V)) (hG : GraphUncolourable G T) (v : V) :
    c ≤ ∑ t ∈ T, dir.real (Event G T x t ∩ {p | Near p (x v)}) :=
  (cap_take_over hx T hG v).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => measureReal_nonneg)

/-- **Item 3 for a system.** -/
theorem ks_cap_take_over {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (v : V) :
    c ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3 with v ∉ t,
      dir.real (Event (orthGraph x) ((orthGraph x).cliqueFinset 3) x t ∩ {p | Near p (x v)}) :=
  cap_take_over (ks_position h) _ h.uncol v

end CapRule
