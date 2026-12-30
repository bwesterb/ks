import NoFourfold.Statement

/-! # Selection: a winner that is beaten -/

open MeasureTheory
open scoped InnerProductSpace

namespace NoFourfold

open Classical TriangleRules
open TakeOver PatternRule StarBases

section
variable {V : Type}

lemma not_shared {T : Finset (Finset V)} {v : V} (h : ¬Shared T v) {s t : Finset V} (hs : s ∈ T)
    (ht : t ∈ T) (vs : v ∈ s) (vt : v ∈ t) : s = t := by
  by_contra hne; exact h ⟨s, hs, t, ht, hne, vs, vt⟩

/-- **Selection** (math-model 019, "Winner selection"; for two shared rays there, here for any list of
nonempty cliques of any size and any multiplicities). -/
theorem selection : Selection := by
  intro V α _ G T f hT hf hG
  let D : Set V := {v | Wins T f v ∧
    (Shared T v ∨ ∀ t ∈ T, v ∈ t → ∀ z ∈ t, Shared T z → ¬Wins T f z)}
  have cov : ∀ {v}, Wins T f v → Covered T v := fun ⟨t, ht, hv, _⟩ => ⟨t, ht, hv⟩
  have hit : ∀ t ∈ T, ∃ v ∈ t, v ∈ D := by
    intro t ht
    obtain ⟨hne, hc⟩ := hT t ht
    by_cases hz : ∃ z ∈ t, Shared T z ∧ Wins T f z
    · obtain ⟨z, hzt, hs, hw⟩ := hz
      exact ⟨z, hzt, hw, Or.inl hs⟩
    · obtain ⟨v, hv, hm⟩ := t.exists_max_image f hne
      have hw : Wins T f v := ⟨t, ht, hv, fun w hw hwv =>
        lt_of_le_of_ne (hm w hw) (hf _ _ (hc w hw v hv hwv))⟩
      have hs : ¬Shared T v := fun hs => hz ⟨v, hv, hs, hw⟩
      refine ⟨v, hv, hw, Or.inr fun t' ht' hv' z hz' zs zw => ?_⟩
      rw [not_shared hs ht' ht hv' hv] at hz'
      exact hz ⟨z, hz', zs, zw⟩
  have key : ∀ v u, v ∈ D → u ∈ D → G.Adj v u → f v < f u → ∃ v, Beaten G T f v := by
    intro v u hv hu hvu hlt
    refine ⟨v, hv.1, u, ⟨hvu, cov hu.1, ?_⟩, hlt⟩
    by_contra hno
    push Not at hno
    obtain ⟨⟨t, ht, hvt, hut⟩, hsh⟩ := hno
    by_cases vs : Shared T v
    · exact (hu.2.resolve_left (hsh vs)) t ht hut v hvt vs hv.1
    · by_cases us : Shared T u
      · exact (hv.2.resolve_left vs) t ht hvt u hut us hu.1
      · obtain ⟨s, hs, hvs, hw⟩ := hv.1
        rw [not_shared vs hs ht hvs hvt] at hw
        exact lt_asymm hlt (hw u hut hvu.ne')
  by_contra hno
  obtain ⟨t, ht, hm⟩ := hG D fun v hv w hw hvw => by
    rcases lt_or_gt_of_ne (hf v w hvw) with h | h
    · exact hno (key v w hv hw hvw h)
    · exact hno (key w v hw hv hvw.symm h)
  obtain ⟨v, hv, hD⟩ := hit t ht
  exact hm v hv hD

variable [Finite V] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : SimpleGraph V}
  {x : V → H} [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- **Selection for directions**, in any dimension: almost every direction lies in the event of a ray. -/
theorem selection_ae (hx : TakeOver.Position G x) {T : Finset (Finset V)}
    (hT : ∀ t ∈ T, t.Nonempty ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w) (hG : GraphUncolourable G T) :
    ∀ᵐ p ∂(volume : Measure H), ∃ v, p ∈ Event G T x v := by
  have h : ∀ᵐ p ∂(volume : Measure H), ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u) := by
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : G.Adj v u
    · have := ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  filter_upwards [h] with p hp
  exact selection G T (fun w => share p (x w)) hT hp hG

end

/-- **The sum of the shares** is at least 1, for every probability measure without mass on null sets. -/
theorem shares_ge_one {V : Type} [Fintype V] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph V} {x : V → H} [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hx : TakeOver.Position G x) {T : Finset (Finset V)}
    (hT : ∀ t ∈ T, t.Nonempty ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w) (hG : GraphUncolourable G T) :
    1 ≤ ∑ v with Covered T v, μ.real (Event G T x v) := by
  have h : ∀ᵐ p ∂μ, p ∈ ⋃ v ∈ Finset.univ.filter (Covered T), Event G T x v := by
    filter_upwards [hμ.ae_le (selection_ae hx hT hG)] with p ⟨v, hv⟩
    obtain ⟨t, ht, hvt, -⟩ := hv.1
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ v, t, ht, hvt⟩)) hv
  have h1 : μ.real (⋃ v ∈ Finset.univ.filter (Covered T), Event G T x v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact h1.symm.le.trans (measureReal_biUnion_finset_le _ _)

end NoFourfold
