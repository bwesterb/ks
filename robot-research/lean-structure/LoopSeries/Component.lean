import LoopSeries.Positive

/-!
# Separating the component of a ray
-/

open Finset

namespace LoopSeries

variable {V ι : Type}

open Classical in
/-- The component of `x` in `L`. -/
noncomputable def comp (L : V → Finset ι) (x : V) : V → Finset ι := fun y => if Relation.ReflTransGen (Linked L) x y then L y else ∅

theorem comp_self (L : V → Finset ι) (x : V) : comp L x x = L x := by simp [comp, Relation.ReflTransGen.refl]

theorem comp_of {L : V → Finset ι} {x y : V} (h : Relation.ReflTransGen (Linked L) x y) : comp L x y = L y := by simp [comp, h]

theorem reach_of_comp {L : V → Finset ι} {x y : V} (h : comp L x y ≠ ∅) : Relation.ReflTransGen (Linked L) x y := by
  by_contra hn; exact h (by simp [comp, hn])

theorem comp_reach {L : V → Finset ι} {x y : V} (h : Relation.ReflTransGen (Linked L) x y) : Relation.ReflTransGen (Linked (comp L x)) x y := by
  induction h with
  | refl => exact .refl
  | @tail b c hb hbc ih =>
    obtain ⟨F, h1, h2⟩ := hbc
    exact ih.tail ⟨F, by rwa [comp_of hb], by rwa [comp_of (hb.tail ⟨F, h1, h2⟩)]⟩

theorem comp_connected {L : V → Finset ι} {x : V} (h : L x ≠ ∅) : ConnectedThrough (comp L x) x :=
  ⟨by rwa [comp_self], fun _ hy => comp_reach (reach_of_comp hy)⟩

/-- **Connected in the sense of the definition = connected in the bipartite graph.** -/
theorem reach_iff (L : V → Finset ι) (x y : V) :
    Relation.ReflTransGen (Linked L) x y ↔ (incidence L).Reachable (.inl x) (.inl y) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hbc ih =>
      obtain ⟨F, h1, h2⟩ := hbc
      exact (ih.trans (SimpleGraph.Adj.reachable (Or.inl ⟨_, F, h1, rfl, rfl⟩))).trans (SimpleGraph.Adj.reachable (Or.inr ⟨_, F, h2, rfl, rfl⟩))
  · rintro ⟨w⟩
    have : ∀ (a b : V ⊕ ι) (_ : (incidence L).Walk a b), (∀ u, a = .inl u → Relation.ReflTransGen (Linked L) x u) →
        (∀ F, a = .inr F → ∃ u, Relation.ReflTransGen (Linked L) x u ∧ F ∈ L u) → ∀ v, b = .inl v → Relation.ReflTransGen (Linked L) x v := by
      intro a b w
      induction w with
      | nil => intro h _; exact h
      | cons hadj _ ih =>
        intro h1 h2
        refine ih ?_ ?_
        · rintro u rfl
          rcases hadj with ⟨_, _, _, _, e⟩ | ⟨z, F, hF, e, e'⟩
          · simp at e
          · obtain ⟨v, hv, hvF⟩ := h2 F e'
            cases e
            exact hv.tail ⟨F, hvF, hF⟩
        · rintro F rfl
          rcases hadj with ⟨z, G, hG, e, e'⟩ | ⟨_, _, _, e, _⟩
          · cases e'
            exact ⟨z, h1 z e, hG⟩
          · simp at e
    exact this _ _ w (fun u e => by cases e; exact .refl) (fun F e => by simp at e) y rfl

/-- `L` is connected through `x` exactly if it uses `x` and every used vertex of the bipartite graph, ray or site, is joined to `x` by a path. -/
theorem connectedThrough_iff (L : V → Finset ι) (x : V) :
    ConnectedThrough L x ↔ L x ≠ ∅ ∧ (∀ y, L y ≠ ∅ → (incidence L).Reachable (.inl x) (.inl y)) ∧
      ∀ y F, F ∈ L y → (incidence L).Reachable (.inl x) (.inr F) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun y hy => (reach_iff L x y).1 (h y hy), fun y F hF => ?_⟩
    exact ((reach_iff L x y).1 (h y (ne_empty_of_mem hF))).trans (SimpleGraph.Adj.reachable (Or.inl ⟨y, F, hF, rfl, rfl⟩))
  · rintro ⟨h0, h, -⟩
    exact ⟨h0, fun y hy => (reach_iff L x y).2 (h y hy)⟩

variable [Fintype V] [Fintype ι]

theorem mem_freeRays {L : V → Finset ι} {x : V} : x ∈ freeRays L ↔ L x = ∅ := by simp [freeRays]

theorem mem_freeSites {L : V → Finset ι} {F : ι} : F ∈ freeSites L ↔ ∀ x, F ∉ L x := by simp [freeSites]

omit [Fintype ι] in
theorem siteDegree_eq_zero {L : V → Finset ι} {F : ι} (h : ∀ x, F ∉ L x) : siteDegree L F = 0 := by simp [siteDegree, h]

theorem siteFactor_zero : siteFactor 0 = 1 := by simp [siteFactor]

open Classical in
/-- Weights multiply over parts without common rays and sites. -/
theorem weight_union (p : V → ℝ) {C R : V → Finset ι} (h1 : ∀ x, C x = ∅ ∨ R x = ∅) (h2 : ∀ F, (∀ x, F ∉ C x) ∨ ∀ x, F ∉ R x) :
    weight p (fun x => C x ∪ R x) = weight p C * weight p R := by
  unfold weight
  have e1 : ∀ F, siteFactor (siteDegree (fun x => C x ∪ R x) F) = siteFactor (siteDegree C F) * siteFactor (siteDegree R F) := by
    intro F
    rcases h2 F with h | h
    · rw [siteDegree_eq_zero h, siteFactor_zero, one_mul]; congr 1; simp [siteDegree, h]
    · rw [siteDegree_eq_zero h, siteFactor_zero, mul_one]; congr 1; simp [siteDegree, h]
  have e2 : ∀ x, rayFactor (p x) (C x ∪ R x).card = rayFactor (p x) (C x).card * rayFactor (p x) (R x).card := by
    intro x
    rcases h1 x with h | h <;> simp [h, rayFactor_zero]
  simp_rw [e1, e2, prod_mul_distrib]; ring

open Classical in
/-- **All subgraphs with a given component**: their weights add up to the weight of the component times the partition function of the rest. -/
theorem sum_comp (M : Family V ι) (p : V → ℝ) (U : Finset V) (h0 : ∀ x ∈ U, p x ≠ 0) (h1 : ∀ x ∈ U, p x ≠ 1)
    {C : V → Finset ι} (hC : C ∈ subgraphs M univ U) {x : V} (hx : ConnectedThrough C x) :
    ∑ L ∈ subgraphs M univ U with comp L x = C, weight p L = weight p C * Z M p (freeSites C) {y ∈ U | y ∈ freeRays C} := by
  rw [exact_formula M p _ _ (fun y hy => h0 y (mem_filter.1 hy).1) (fun y hy => h1 y (mem_filter.1 hy).1), mul_sum]
  rw [mem_subgraphs] at hC
  symm
  refine sum_nbij' (fun R y => C y ∪ R y) (fun L y => if C y = ∅ then L y else ∅) ?_ ?_ ?_ ?_ ?_
  · intro R hR
    rw [mem_subgraphs] at hR
    have hR' : ∀ y, C y ≠ ∅ → R y = ∅ := fun y hy => (hR y).1 fun h => hy (mem_freeRays.1 (mem_filter.1 h).2)
    have hRs : ∀ y F, F ∈ R y → ∀ z, F ∉ C z := fun y F hF => mem_freeSites.1 ((hR y).2 F hF).1
    refine mem_filter.2 ⟨mem_subgraphs.2 fun y => ⟨fun hy => ?_, fun F hF => ⟨mem_univ _, ?_⟩⟩, ?_⟩
    · rw [(hC y).1 hy, (hR y).1 fun h => hy (mem_filter.1 h).1, empty_union]
    · rcases mem_union.1 hF with h | h
      · exact ((hC y).2 F h).2
      · exact ((hR y).2 F h).2
    · have up : ∀ y, Relation.ReflTransGen (Linked C) x y → Relation.ReflTransGen (Linked fun y => C y ∪ R y) x y := fun y h =>
        Relation.ReflTransGen.mono (r := Linked C) (p := Linked fun y => C y ∪ R y)
          (fun _ _ ⟨F, ha, hb⟩ => ⟨F, mem_union_left _ ha, mem_union_left _ hb⟩) _ _ h
      have down : ∀ y, Relation.ReflTransGen (Linked fun y => C y ∪ R y) x y → C y ≠ ∅ := by
        intro y h
        induction h with
        | refl => exact hx.1
        | @tail b c _ hbc ih =>
          obtain ⟨F, ha, hb⟩ := hbc
          beta_reduce at ha hb
          rw [hR' b ih, union_empty] at ha
          rcases mem_union.1 hb with h | h
          · exact ne_empty_of_mem h
          · exact absurd ha (hRs c F h b)
      funext y
      by_cases hy : C y = ∅
      · by_contra hne
        exact down y (reach_of_comp (by rwa [hy] at hne)) hy
      · rw [comp_of (up y (hx.2 y hy)), hR' y hy, union_empty]
  · intro L hL
    obtain ⟨hL, hc⟩ := mem_filter.1 hL
    rw [mem_subgraphs] at hL
    refine mem_subgraphs.2 fun y => ⟨fun hy => ?_, fun F hF => ?_⟩
    · by_cases h : C y = ∅
      · rw [if_pos h]; exact (hL y).1 fun hU => hy (mem_filter.2 ⟨hU, mem_freeRays.2 h⟩)
      · rw [if_neg h]
    · by_cases h : C y = ∅
      · rw [if_pos h] at hF
        refine ⟨mem_freeSites.2 fun z hz => ?_, ((hL y).2 F hF).2⟩
        have rz : Relation.ReflTransGen (Linked L) x z := reach_of_comp (by rw [hc]; exact ne_empty_of_mem hz)
        have ry := rz.tail (c := y) ⟨F, by rw [← comp_of rz, hc]; exact hz, hF⟩
        rw [← comp_of ry, hc, h] at hF
        simp at hF
      · rw [if_neg h] at hF; simp at hF
  · intro R hR
    rw [mem_subgraphs] at hR
    funext y
    by_cases h : C y = ∅
    · simp [h]
    · simp only [if_neg h]
      exact ((hR y).1 fun h' => h (mem_freeRays.1 (mem_filter.1 h').2)).symm
  · intro L hL
    obtain ⟨hL, hc⟩ := mem_filter.1 hL
    funext y
    by_cases h : C y = ∅
    · simp [h]
    · simp only [if_neg h, union_empty]
      rw [← hc, comp_of (reach_of_comp (by rwa [hc]))]
  · intro R hR
    rw [mem_subgraphs] at hR
    refine (weight_union p (fun y => ?_) fun F => ?_).symm
    · by_cases h : C y = ∅
      · exact Or.inl h
      · exact Or.inr ((hR y).1 fun h' => h (mem_freeRays.1 (mem_filter.1 h').2))
    · by_cases h : F ∈ freeSites C
      · exact Or.inl (mem_freeSites.1 h)
      · exact Or.inr fun y hF => h ((hR y).2 F hF).1

open Classical in
/-- **Sorting by the component of `x`**, for the subgraphs whose set of sites at `x` is not empty and has the property `P`. -/
theorem sum_by_comp (M : Family V ι) (p : V → ℝ) (U : Finset V) (h0 : ∀ x ∈ U, p x ≠ 0) (h1 : ∀ x ∈ U, p x ≠ 1) (x : V)
    (P : Finset ι → Prop) (hP : ¬P ∅) :
    ∑ L ∈ subgraphs M univ U with P (L x), weight p L
      = ∑ C ∈ subgraphs M univ U with ConnectedThrough C x ∧ P (C x), weight p C * Z M p (freeSites C) {y ∈ U | y ∈ freeRays C} := by
  rw [← sum_fiberwise_of_maps_to (g := fun L => comp L x) (t := {C ∈ subgraphs M univ U | ConnectedThrough C x ∧ P (C x)})]
  · refine sum_congr rfl fun C hC => ?_
    obtain ⟨hC, hx, hPC⟩ := mem_filter.1 hC
    rw [← sum_comp M p U h0 h1 hC hx]
    refine sum_congr ?_ fun _ _ => rfl
    ext L
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h, _⟩, e⟩; exact ⟨h, e⟩
    · rintro ⟨h, e⟩; exact ⟨⟨h, by rw [← comp_self L x, e]; exact hPC⟩, e⟩
  · intro L hL
    obtain ⟨hL, hPL⟩ := mem_filter.1 hL
    refine mem_filter.2 ⟨mem_subgraphs.2 fun y => ?_, comp_connected fun e => hP (e ▸ hPL), by rwa [comp_self]⟩
    rw [mem_subgraphs] at hL
    by_cases h : Relation.ReflTransGen (Linked L) x y
    · rw [comp_of h]; exact hL y
    · simp [comp, h]

end LoopSeries
