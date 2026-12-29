import PatternRule.Pairs
import PatternRule.General
import PatternRule.ThreeAreas
import Exchange.Examples

/-!
# Controls

* `ck_star`: the hypotheses of `pattern_rule` can be met: Conway and Kochen's 31 rays, weights 1.
* `gaps_cover`: weights 1 give the old bound: number of bases times `g` is at least 1.
* `star_needed`: without (∗) the rule is false.
* `right_angles_needed`: without the right angles it is false (for a point mass).
* `ck_no_charges`: charges for Conway-Kochen with (∗) always cost at least 1, so the bound on the sum
  in `three_areas` cannot be left out.
* `cover_needed`: `three_areas` is false without its condition (∗).
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace PatternRule.Examples

open TriangleRules StarBases PatternRule

/-- A Kochen-Specker system has an uncolourable graph. -/
lemma ks_uncolourable {V : Type} [Fintype V] {x : V → E} (h : IsKS x) :
    GraphUncolourable (orthGraph x) ((orthGraph x).cliqueFinset 3) := by
  intro c hc
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.uncolourable c
    fun v hv w hw hne ho => hc v hv w hw ⟨hne, ho⟩
  refine ⟨{u, v, w}, tri_of_adj (G := orthGraph x) ⟨h1, h4⟩ ⟨h2, h5⟩ ⟨h3, h6⟩, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro a (rfl | rfl | rfl)
  exacts [h7, h8, h9]

lemma one_star {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}
    (h : GraphUncolourable G T) : Star G T fun _ _ => 1 := by
  intro D hD
  obtain ⟨t, ht, hm⟩ := h D hD
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hm⟩⟩

/-- The hypotheses of `pattern_rule` can be met (by Conway and Kochen's 31 rays). -/
theorem ck_star : ∃ (V : Type) (_ : Fintype V) (x : V → E), Fintype.card V = 31 ∧ IsKS x ∧
    Star (orthGraph x) ((orthGraph x).cliqueFinset 3) fun _ _ => 1 :=
  ⟨Fin 31, inferInstance, Exchange.Examples.ck, by simp, Exchange.Examples.ck_isKS,
    one_star (ks_uncolourable Exchange.Examples.ck_isKS)⟩

/-- Weights 1: the gaps cover the sphere, so there are at least nine bases. -/
theorem gaps_cover {V : Type} [Fintype V] (x : V → E) (h : IsKS x) :
    1 ≤ ((orthGraph x).cliqueFinset 3).card * g := by
  have h1 := pattern_rule x _ h (one_star (ks_uncolourable h))
  refine h1.trans_eq ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
    SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
  rw [average, setIntegral_const, smul_eq_mul, mul_one, dir_real,
    ← sh_gap (h.ne_zero a) (h.ne_zero b) (h.ne_zero c) hab.2 hac.2 hbc.2]
  congr 1
  ext p
  simp [Misses, capSet, gap]

/-- Without (∗) the conclusion is false: weights 0. -/
theorem star_needed : ∃ (V : Type) (_ : Fintype V) (x : V → E), IsKS x ∧
    ¬1 ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3, average (orthGraph x) x (fun _ _ => 0) t :=
  ⟨Fin 31, inferInstance, Exchange.Examples.ck, Exchange.Examples.ck_isKS, by simp [average]⟩

/-- Without the right angles the conclusion is false: all rays on one line, all directions there. -/
theorem right_angles_needed : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
    (T : Finset (Finset V)) (x : V → E) (μ : Measure E) (_ : IsProbabilityMeasure μ), (∀ v, x v ≠ 0) ∧
    Star G T (fun _ _ => 1) ∧
    ¬1 ≤ ∑ t ∈ T, ∫ _ in {p | Misses t (capSet x p)}, (1 : ℝ) ∂μ := by
  have h0 : ax 0 ≠ 0 := by
    intro h; have := ax_orthonormal.1 0; rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨V, hV, y, -, -, hy⟩ := ck_star
  refine ⟨V, hV, _, _, fun _ => ax 0, Measure.dirac (ax 0), inferInstance, fun _ => h0, hy, ?_⟩
  rw [Finset.sum_eq_zero]
  · norm_num
  · intro t ht
    have hc := (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq
    obtain ⟨v, hv⟩ : t.Nonempty := Finset.card_pos.1 (by omega)
    have : {p : E | Misses t (capSet (fun _ : V => ax 0) p)} ⊆ (cap (ax 0))ᶜ :=
      fun p hp h => hp v hv h
    have hz : (Measure.dirac (ax 0)) {p : E | Misses t (capSet (fun _ : V => ax 0) p)} = 0 := by
      refine measure_mono_null this ?_
      rw [Measure.dirac_apply' _ (measurableSet_cap _).compl, Set.indicator_of_notMem]
      simp only [Set.mem_compl_iff, not_not]
      change Near (ax 0) (ax 0)
      unfold Near
      rw [real_inner_self_eq_norm_sq, ax_orthonormal.1 0]; norm_num
    rw [setIntegral_measure_zero _ hz]

/-- Conway and Kochen's graph has a position, so no charges can meet all hypotheses: whenever they
fit and satisfy (∗), the sum is at least 1. -/
theorem ck_no_charges {ι : Type} [Fintype ι] (R : ι → Charge (Fin 31))
    (h1 : ∀ i, (R i).Fits (orthGraph Exchange.Examples.ck))
    (h2 : ∀ D : Set (Fin 31), Indep (orthGraph Exchange.Examples.ck) D →
      1 ≤ ∑ i, if (R i).Paid D then (R i).c else 0) :
    1 ≤ ∑ i, (R i).c * (R i).seen.area := by
  by_contra h
  exact three_areas _ R h1 h2 (not_le.1 h)
    ⟨_, isPosition_orthGraph Exchange.Examples.ck_isKS.ne_zero⟩

/-- The empty graph on one vertex has a position, and the empty family of charges
satisfies everything but (∗). -/
theorem cover_needed : (∃ x : Fin 1 → E, IsPosition ⊥ x) ∧
    (∀ i : Empty, (i.elim : Charge (Fin 1)).Fits ⊥) ∧
    ∑ i : Empty, (i.elim : Charge (Fin 1)).c * (i.elim : Charge (Fin 1)).seen.area < 1 := by
  have h0 : ax 0 ≠ 0 := by
    intro h; have := ax_orthonormal.1 0; rw [h, norm_zero] at this; exact zero_ne_one this
  exact ⟨⟨fun _ => ax 0, fun _ => h0, fun _ _ h => h.elim⟩, fun i => i.elim, by simp⟩

end PatternRule.Examples
