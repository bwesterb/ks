import IntegralTurns.Forest

/-! # Counting in a forest, and solving constraints along a forest -/

open SimpleGraph

namespace IntegralTurns

section Euler
open Classical
variable {W : Type} [Fintype W] {G : SimpleGraph W}

/-- **Euler's formula for a forest**: the sum of the degrees is twice (points - components). -/
theorem degree_sum (h : G.IsAcyclic) : ∑ w, G.degree w + 2 * Nat.card G.ConnectedComponent = 2 * Fintype.card W := by
  have one : ∀ c : G.ConnectedComponent, ∑ w with G.connectedComponentMk w = c, G.degree w + 2 =
      2 * (Finset.univ.filter fun w => G.connectedComponentMk w = c).card := by
    intro c
    have ht := (h.isTree_connectedComponent c).card_edgeFinset
    have hs := sum_degrees_eq_twice_card_edges c.toSimpleGraph
    have a : ∑ w with G.connectedComponentMk w = c, G.degree w = ∑ w : c, c.toSimpleGraph.degree w := by
      symm
      refine Finset.sum_bij (fun w _ => w.1) (fun w _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, w.2⟩) (fun w _ w' _ e => Subtype.ext e)
        (fun w hw => ⟨⟨w, (Finset.mem_filter.1 hw).2⟩, Finset.mem_univ _, rfl⟩) fun w _ => ?_
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u _ => u.1) (fun u hu => ?_) (fun u _ u' _ e => Subtype.ext e) fun u hu => ?_
      · rw [mem_neighborFinset] at hu ⊢; exact hu
      · rw [mem_neighborFinset] at hu
        refine ⟨⟨u, ?_⟩, ?_, rfl⟩
        · exact (ConnectedComponent.eq.2 hu.reachable.symm).trans w.2
        · rw [mem_neighborFinset]; exact hu
    have b : (Finset.univ.filter fun w => G.connectedComponentMk w = c).card = Fintype.card c := by
      symm; exact Fintype.card_of_subtype _ fun w => by simp; rfl
    rw [a, hs, b, ← ht]; ring
  have e1 : ∑ w, G.degree w = ∑ c : G.ConnectedComponent, ∑ w with G.connectedComponentMk w = c, G.degree w :=
    (Finset.sum_fiberwise _ _ _).symm
  have e2 : Fintype.card W = ∑ c : G.ConnectedComponent, (Finset.univ.filter fun w => G.connectedComponentMk w = c).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
  rw [e1, e2, Finset.mul_sum, ← Finset.sum_congr rfl fun c _ => one c, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul, mul_comm 2]

variable {V Φ : Type} [Fintype V] [Fintype Φ] {K : V → Φ → Prop}

/-- In a bipartite forest: incidences + components = rays + frames. -/
theorem euler (h : (keptGraph K).IsAcyclic) : ∑ v, (framesAt K v).card + trees K = Fintype.card V + Fintype.card Φ := by
  have h0 := degree_sum h
  have a : ∀ v : V, (keptGraph K).degree (.inl v) = (framesAt K v).card := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun F _ => .inr F) (fun F hF => ?_) (fun F _ G _ e => Sum.inr.inj e) fun u hu => ?_
    · rw [mem_neighborFinset]; exact (mem_framesAt (mem := K)).1 hF
    · rw [mem_neighborFinset] at hu
      rcases u with u | F
      exacts [hu.elim, ⟨F, mem_framesAt.2 hu, rfl⟩]
  have b : ∀ F : Φ, (keptGraph K).degree (.inr F) = (Finset.univ.filter (K · F)).card := by
    intro F
    rw [← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun v _ => .inl v) (fun v hv => ?_) (fun F _ G _ e => Sum.inl.inj e) fun u hu => ?_
    · rw [mem_neighborFinset]; exact (Finset.mem_filter.1 hv).2
    · rw [mem_neighborFinset] at hu
      rcases u with v | F
      exacts [⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, rfl⟩, hu.elim]
  have c : ∑ v : V, (framesAt K v).card = ∑ F : Φ, (Finset.univ.filter (K · F)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.univ) (t := Finset.univ) K
  rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun v _ => a v, Finset.sum_congr rfl fun F _ => b F, ← c, Fintype.card_sum] at h0
  unfold trees; omega

end Euler

/-! ### Constraints along a forest -/

/-- **Constraints along a forest can be satisfied** (section 3).  Each ray `v` has a nonempty set `A v` of values, each frame `F` a set `P F` of
assignments, and any value at any one ray of the frame can be extended.  Then all frames can be satisfied together. -/
theorem solve {V Φ L : Type} {K : V → Φ → Prop} (hK : (keptGraph K).IsAcyclic) {A : V → L → Prop} {P : Φ → (V → L) → Prop}
    (hne : ∀ v, ∃ a, A v a) (h0 : ∀ F, ∃ s, P F s) (hs : ∀ F s, P F s → ∀ v, K v F → A v (s v))
    (h1 : ∀ F v a, K v F → A v a → ∃ s, P F s ∧ s v = a) :
    ∃ c : V → L, (∀ v, A v (c v)) ∧ ∀ F, ∃ s, P F s ∧ ∀ v, K v F → c v = s v := by
  classical
  let H := keptGraph K
  let root : V ⊕ Φ → V ⊕ Φ := fun w => (H.connectedComponentMk w).out
  let lev : V ⊕ Φ → ℕ := fun w => H.dist (root w) w
  have hroot : ∀ w, H.Reachable (root w) w := fun w => ConnectedComponent.eq.1 (Quot.out_eq (H.connectedComponentMk w))
  have hsame : ∀ u w, H.Adj u w → root u = root w := fun u w h => by
    simp only [root]; rw [ConnectedComponent.eq.2 h.reachable]
  have hlev : ∀ u w, H.Adj u w → lev u ≠ lev w := fun u w h => by
    simp only [lev]; rw [← hsame u w h]; exact hK.dist_ne_of_adj h (hroot u)
  have huniq : ∀ u u' w, H.Adj u w → H.Adj u' w → lev u < lev w → lev u' < lev w → u = u' := by
    have key : ∀ u w, H.Adj u w → lev u < lev w → ∃ p : H.Walk (root w) w, p.IsPath ∧ p.penultimate = u := by
      intro u w h hl
      obtain ⟨p, hp, hd⟩ := (hroot u).exists_path_of_dist
      have hw : w ∉ p.support := fun hm => by
        have h2 := H.dist_le (p.takeUntil w hm)
        have h3 := p.length_takeUntil_le hm
        have : lev w ≤ lev u := by
          simp only [lev]; rw [← hsame u w h, ← hd]; exact h2.trans h3
        omega
      rw [← hsame u w h]
      exact ⟨p.concat h, hp.concat hw h, Walk.penultimate_concat _ _⟩
    intro u u' w h h' hl hl'
    obtain ⟨p, hp, e⟩ := key u w h hl
    obtain ⟨p', hp', e'⟩ := key u' w h' hl'
    have := (hK.subsingleton_path (root w) w).elim ⟨p, hp⟩ ⟨p', hp'⟩
    rw [← e, ← e', Subtype.mk.inj this]
  choose s0 hs0 using h0
  choose d hd using hne
  choose ex hex using h1
  -- the assignment of a frame, given the values at the rays of lower level
  let sol : (F : Φ) → ((u : V) → lev (.inl u) < lev (.inr F) → {a // A u a}) → {s : V → L // P F s} := fun F ih =>
    if h : ∃ u, K u F ∧ lev (.inl u) < lev (.inr F) then
      ⟨ex F h.choose (ih _ h.choose_spec.2).1 h.choose_spec.1 (ih _ h.choose_spec.2).2, (hex _ _ _ _ _).1⟩
    else ⟨s0 F, hs0 F⟩
  let step : (v : V) → ((u : V) → lev (.inl u) < lev (.inl v) → {a // A u a}) → {a // A v a} := fun v ih =>
    if h : ∃ F, K v F ∧ lev (.inr F) < lev (.inl v) then
      ⟨(sol h.choose fun u hu => ih u (hu.trans h.choose_spec.2)).1 v, hs _ _ (sol h.choose fun u hu => ih u (hu.trans h.choose_spec.2)).2 v h.choose_spec.1⟩
    else ⟨d v, hd v⟩
  let wf : WellFounded fun u v : V => lev (.inl u) < lev (.inl v) := (measure fun v : V => lev (.inl v)).wf
  let c : (v : V) → {a // A v a} := wf.fix step
  have hc : ∀ v, c v = step v fun u _ => c u := fun v => wf.fix_eq step v
  refine ⟨fun v => (c v).1, fun v => (c v).2, fun F => ⟨(sol F fun u _ => c u).1, (sol F fun u _ => c u).2, fun v hv => ?_⟩⟩
  rcases lt_or_gt_of_ne (hlev (.inl v) (.inr F) hv) with hl | hl
  · have h : ∃ u, K u F ∧ lev (.inl u) < lev (.inr F) := ⟨v, hv, hl⟩
    have e : h.choose = v := Sum.inl.inj (huniq (.inl _) (.inl v) (.inr F) h.choose_spec.1 hv h.choose_spec.2 hl)
    have hS : (sol F fun u _ => c u).1 = ex F h.choose (c h.choose).1 h.choose_spec.1 (c h.choose).2 := by
      simp only [sol]; rw [dite_eq_left h]
    have k := (hex F h.choose (c h.choose).1 h.choose_spec.1 (c h.choose).2).2
    have k' : (c h.choose).1 = (c v).1 := by rw [e]
    change (c v).1 = (sol F fun u _ => c u).1 v
    rw [hS]
    refine k'.symm.trans (k.symm.trans ?_)
    exact congrArg (ex F h.choose (c h.choose).1 h.choose_spec.1 (c h.choose).2) e
  · have h : ∃ F, K v F ∧ lev (.inr F) < lev (.inl v) := ⟨F, hv, hl⟩
    have e : h.choose = F := Sum.inr.inj (huniq (.inr _) (.inr F) (.inl v) h.choose_spec.1 hv h.choose_spec.2 hl)
    have hS : (c v).1 = (sol h.choose fun u _ => c u).1 v := by
      rw [hc]; simp only [step]; rw [dite_eq_left h]
    change (c v).1 = _
    rw [hS, e]

end IntegralTurns
