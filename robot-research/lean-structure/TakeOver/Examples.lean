import TakeOver.General
import TakeOver.Degrees
import Exchange.Examples
import PatternRule.Pairs

/-!
# Controls

* `ck_theorem_A`, `ck_table_sum`: the hypotheses can be met: the 31 rays of Conway and Kochen.
* `uncolourable_needed`: one ray that is a base by itself has a colouring, and the sum is 0.
* `mates_needed`: if the mates that lie in a second base did not count either, Theorem A would be
  false: the three axes with their three pairs as (partial) bases.
* `ties_matter`: with ties, `<` is false.   `volume_needed`: for a point mass the sum can be 0.
* `half_needed`: weights that pay for the sets with one failing base need not satisfy (∗).
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace TakeOver.Examples

open TriangleRules StarBases PatternRule Exchange.Examples

theorem ck_theorem_A : ∃ (V : Type) (_ : Fintype V) (x : V → E), Fintype.card V = 31 ∧ IsKS x ∧
    1 ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3,
      dir.real (Event (orthGraph x) ((orthGraph x).cliqueFinset 3) x t) :=
  ⟨Fin 31, inferInstance, ck, by simp, ck_isKS, ks_theorem_A ck_isKS⟩

lemma ks_table_example {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (v₀ : V) :
    ∃ (Γ : (Fin 3 → ℕ) → ℝ) (e : Finset V → Fin 3 → V),
    IsTable Γ ∧ Numbers (orthGraph x) ((orthGraph x).cliqueFinset 3) e ∧
    1 ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3,
      Γ fun i => deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t (e t i) := by
  obtain ⟨e, he⟩ := numbers_exist (orthGraph x) ((orthGraph x).cliqueFinset 3)
    (fun t ht => (SimpleGraph.mem_cliqueFinset_iff).1 ht) v₀
  exact ⟨_, e, table_gap, he, ks_table_sum table_gap h he⟩

/-- All hypotheses of `ks_table_sum` hold together. -/
theorem ck_table_sum : ∃ (V : Type) (_ : Fintype V) (x : V → E) (Γ : (Fin 3 → ℕ) → ℝ)
    (e : Finset V → Fin 3 → V), Fintype.card V = 31 ∧ IsKS x ∧
    IsTable Γ ∧ Numbers (orthGraph x) ((orthGraph x).cliqueFinset 3) e ∧
    1 ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3,
      Γ fun i => deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t (e t i) := by
  obtain ⟨Γ, e, h⟩ := ks_table_example ck_isKS 0
  exact ⟨Fin 31, inferInstance, ck, Γ, e, by simp, ck_isKS, h⟩

lemma ax_ne (i : Fin 3) : ax i ≠ 0 := by
  intro h; have := ax_orthonormal.1 i; rw [h, norm_zero] at this; exact zero_ne_one this

theorem uncolourable_needed : ∃ (G : SimpleGraph (Fin 1)) (x : Fin 1 → E), Position G x ∧
    ∑ t ∈ ({{0}} : Finset (Finset (Fin 1))), dir.real (Event G {{0}} x t) = 0 := by
  refine ⟨⊥, fun _ => ax 0, ⟨fun _ => ax_ne 0, fun _ _ h => h.elim⟩, ?_⟩
  rw [Finset.sum_singleton]
  refine (congrArg dir.real ?_).trans measureReal_empty
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨-, u, hu, -⟩ := hp 0 (by simp)
  exact hu.1

/-- The three pairs of axes. -/
def edges : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}

lemma edges_uncol : GraphUncolourable (⊤ : SimpleGraph (Fin 3)) edges := by
  intro c hc
  have h : ∀ i j : Fin 3, i ≠ j → i ∈ c → j ∉ c := fun i j hij hi hj => hc i hi j hj hij
  by_cases h0 : 0 ∈ c
  · exact ⟨{1, 2}, by simp [edges], by simp [h 0 1 (by decide) h0, h 0 2 (by decide) h0]⟩
  by_cases h1 : 1 ∈ c
  · exact ⟨{0, 2}, by simp [edges], by simp [h0, h 1 2 (by decide) h1]⟩
  · exact ⟨{0, 1}, by simp [edges], by simp [h0, h1]⟩

lemma axes_position : Position (⊤ : SimpleGraph (Fin 3)) ax :=
  ⟨ax_ne, fun _ _ h => ax_orthonormal.2 h⟩

/-- An uncolourable graph with a position in which no vertex has a neighbour outside its bases: a
rule in which mates never count would have no event at all. -/
theorem mates_needed : GraphUncolourable (⊤ : SimpleGraph (Fin 3)) edges ∧
    Position (⊤ : SimpleGraph (Fin 3)) ax ∧
    ¬∃ t ∈ edges, ∀ v ∈ t, ∃ u, (⊤ : SimpleGraph (Fin 3)).Adj v u ∧ u ∉ t ∧
      ¬∃ s ∈ edges, u ∈ s ∧ v ∈ s := by
  refine ⟨edges_uncol, axes_position, ?_⟩
  simp only [edges, SimpleGraph.top_adj]
  decide

theorem ties_matter : ¬∃ t ∈ edges, ∀ v ∈ t, ∃ u, Counts (⊤ : SimpleGraph (Fin 3)) edges t v u ∧
    (fun _ : Fin 3 => 0) v < (fun _ : Fin 3 => 0) u := by
  rintro ⟨t, ht, h⟩
  have : t.Nonempty := by
    simp only [edges, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp
  obtain ⟨v, hv⟩ := this
  obtain ⟨u, -, hu⟩ := h v hv
  exact lt_irrefl _ hu

/-- For the point mass at the origin all events of a system have share 0: some condition on the
measure is needed. -/
theorem volume_needed {V : Type} [Fintype V] (x : V → E) :
    ∑ t ∈ (orthGraph x).cliqueFinset 3, (Measure.dirac (0 : E)).real
      (Event (orthGraph x) ((orthGraph x).cliqueFinset 3) x t) = 0 := by
  refine Finset.sum_eq_zero fun t ht => ?_
  have hc := (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq
  obtain ⟨v, hv⟩ : t.Nonempty := Finset.card_pos.1 (by omega)
  have : (0 : E) ∉ Event (orthGraph x) ((orthGraph x).cliqueFinset 3) x t := fun h => by
    obtain ⟨-, u, -, hu⟩ := h v hv
    simp [share] at hu
  rw [measureReal_def, Measure.dirac_apply' _ (measurable_event _ _),
    Set.indicator_of_notMem this, ENNReal.toReal_zero]

/-- On the three axes: weight 1 for every neighbour pays for all sets with one failing base, but
nothing is paid for the empty set. -/
theorem half_needed :
    (∀ t ∈ edges, PaysAlone (⊤ : SimpleGraph (Fin 3)) edges t ⟨0, fun _ => 1, fun _ _ => 0⟩) ∧
    ¬Valid (⊤ : SimpleGraph (Fin 3)) edges fun _ => ⟨0, fun _ => 1, fun _ _ => 0⟩ := by
  constructor
  · intro t ht
    refine ⟨⟨le_rfl, fun _ => zero_le_one, fun _ _ => le_rfl⟩, fun D hD hf => ?_⟩
    have hmiss : ∀ s ∈ edges, s ≠ t → ∃ v ∈ s, v ∈ D := by
      intro s hs hst
      by_contra h
      push Not at h
      exact hst (Finset.mem_singleton.1 (hf ▸ Finset.mem_filter.2 ⟨hs, h⟩))
    have hmt : Misses t D :=
      (Finset.mem_filter.1 (hf ▸ Finset.mem_singleton_self t : t ∈ failing edges D)).2
    have hne : t.Nonempty ∧ ∃ s ∈ edges, s ≠ t := by
      simp only [edges, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> refine ⟨by simp, ?_⟩ <;> simp only [edges] <;> decide
    obtain ⟨⟨a, ha⟩, s, hs, hst⟩ := hne
    obtain ⟨v, -, hvD⟩ := hmiss s hs hst
    have hvt : v ∉ t := fun h => hmt v h hvD
    have hmem : v ∈ ({v ∈ nbrs (⊤ : SimpleGraph (Fin 3)) t | v ∈ D} : Finset (Fin 3)) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hvt, a, ha, ?_⟩, hvD⟩
      exact fun h => hvt (h ▸ ha)
    simp only [pay, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    exact_mod_cast Finset.card_pos.2 ⟨v, hmem⟩
  · rintro ⟨-, h⟩
    have := h ∅ fun _ hv => hv.elim
    simp only [pay, Set.mem_empty_iff_false, Finset.filter_false, false_and, Finset.sum_empty,
      add_zero, Finset.sum_const_zero] at this
    linarith

end TakeOver.Examples
