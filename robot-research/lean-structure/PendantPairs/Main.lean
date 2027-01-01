import PendantPairs.Statement
import PathsAndCycle.Main
import SlidingBasis.Main

/-! # The theorem and the shape -/

open Classical Finset TriangleRules
open TwoThreefold (bases)
open LooseFull PathsAndCycle

namespace PendantPairs

variable {W : Type} [Fintype W] {Γ : SimpleGraph W} {g g' : W → W}

/-- **Which root**: if a full vertex has fewer than two pendant neighbours, 011 is the greatest profile. -/
theorem max_011 (h3 : ∀ v, Γ.degree v ≤ 3) (hI : ∀ v w, Γ.degree v = 3 → Γ.degree w = 3 → ¬Γ.Adj v w) (hp : ∀ v, Γ.degree v = 3 → ∃ w, Γ.Adj v w ∧ Γ.degree w = 1)
    {v : W} (hv : Γ.degree v = 3) (hn : (univ.filter fun w => Γ.Adj v w ∧ Γ.degree w = 1).card < 2) : ∃ F, IsMax Γ F ∧ prof Γ F = [0,1,1] := by
  have le1 : ∀ u, Γ.degree u = 3 → ∀ n ∈ prof Γ u, n ≤ 1 := by
    intro u hu n hn
    rw [← Multiset.mem_coe, prof_coe, Multiset.mem_map] at hn
    obtain ⟨w, hw, rfl⟩ := hn
    have hw := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    have := h3 w; have : Γ.degree w ≠ 3 := fun h => hI u w hu h hw
    omega
  have zero : ∀ u, Γ.degree u = 3 → 0 ∈ prof Γ u := by
    intro u hu
    obtain ⟨w, hw, d⟩ := hp u hu
    rw [← Multiset.mem_coe, prof_coe, Multiset.mem_map]
    exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 hw, by rw [d]⟩
  have two : 2 ≤ (prof Γ v).countP (fun n => 1 ≤ n) := by
    rw [prof_count]
    have e := card_filter_add_card_filter_not (s := Γ.neighborFinset v) fun w => 1 ≤ Γ.degree w - 1
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv] at e
    have : ((Γ.neighborFinset v).filter fun w => ¬1 ≤ Γ.degree w - 1).card ≤ (univ.filter fun w => Γ.Adj v w ∧ Γ.degree w = 1).card := by
      refine card_le_card fun w hw => ?_
      obtain ⟨a, b⟩ := mem_filter.1 hw
      have a := (SimpleGraph.mem_neighborFinset _ _ _).1 a
      have : 0 < Γ.degree w := (Γ.degree_pos_iff_exists_adj w).2 ⟨v, a.symm⟩
      exact mem_filter.2 ⟨mem_univ _, a, by omega⟩
    omega
  obtain ⟨F, m⟩ := exists_max hv
  have k1 : ∀ p ∈ profiles, (∀ n ∈ p, n ≤ 1) → 2 ≤ p.countP (fun n => 1 ≤ n) → rank [0,1,1] ≤ rank p := by decide
  have k2 : ∀ p ∈ profiles, (∀ n ∈ p, n ≤ 1) → 0 ∈ p → rank [0,1,1] ≤ rank p → p = [0,1,1] := by decide
  exact ⟨F, m, k2 _ (prof_mem h3 m.1) (le1 F m.1) (zero F m.1) ((k1 _ (prof_mem h3 hv) (le1 v hv) two).trans (m.2 v hv))⟩

/-- **The theorem of 094e.** -/
theorem twoPendants (H : ThirteenBases) (C : Cost046f) (R : Runs094) (R' : Runs094b) (R'' : Run094c) (Q : Runs094e) : SlidingBasis.TwoPendants := by
  intro V _ x h P hP
  by_contra k
  obtain ⟨F, m, e⟩ := max_011 h.le_three (flat_apart H C R R' h) (fun v hv => fullHasPendant H C R R' R'' V x h v ((h.full_iff v).1 hv)) ((h.full_iff P).2 hP) (not_le.1 k)
  have hl := atMostTwoLoose H C R V x h
  rw [← h.numLoose] at hl
  exact Q _ hl x (h.critical H) h F m e rfl

/-! ### The shape -/

theorem Pair.mem (h : Pair Γ g g') {v : W} (hv : Γ.degree v = 3) : v ∈ Rest2 Γ g g' := by
  rintro ⟨u, hu, e | e⟩
  · have := (h.one u hu).2; rw [e] at this; omega
  · have := (h.two u hu).2; rw [e] at this; omega

/-- Only the full vertices lose edges, two each. -/
theorem Pair.degree (h : Pair Γ g g') (v : Rest2 Γ g g') : (rest2 Γ g g').degree v + (if Γ.degree v = 3 then 2 else 0) = Γ.degree v := by
  have e1 : (rest2 Γ g g').degree v = ((Γ.neighborFinset v).filter fun w => w ∈ Rest2 Γ g g').card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun w _ => w.1) (fun w hw => ?_) (fun _ _ _ _ => Subtype.ext) fun w hw => ?_
    · rw [SimpleGraph.mem_neighborFinset] at hw
      exact mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hw, w.2⟩
    · rw [mem_filter, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨⟨w, hw.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 hw.1, rfl⟩
  have e2 := card_filter_add_card_filter_not (s := Γ.neighborFinset v) fun w => w ∈ Rest2 Γ g g'
  rw [SimpleGraph.card_neighborFinset_eq_degree, ← e1] at e2
  refine Eq.trans (congrArg (_ + ·) ?_) e2
  split_ifs with d
  · symm; rw [card_eq_two]
    refine ⟨g v, g' v, h.ne v d, ?_⟩
    ext w; simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨u, hu, e⟩ := not_not.1 b
      rcases e with rfl | rfl
      · exact Or.inl (by rw [only h.one hu a])
      · exact Or.inr (by rw [only h.two hu a])
    · rintro (rfl | rfl)
      · exact ⟨(h.one v d).1, not_not.2 ⟨v, d, Or.inl rfl⟩⟩
      · exact ⟨(h.two v d).1, not_not.2 ⟨v, d, Or.inr rfl⟩⟩
  · symm; rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine not_not.2 ?_
    rintro ⟨u, hu, rfl | rfl⟩
    · exact d (only h.one hu hw ▸ hu)
    · exact d (only h.two hu hw ▸ hu)

/-- **Section 2 for any graph**: degrees at most two, `f` marked vertices of degree one, no two joined, `13 - 2 f` vertices and `10 - 2 f` edges. -/
theorem code_of {U : Type} [Fintype U] {Δ : SimpleGraph U} (M : U → Prop) [DecidablePred M] (d2 : ∀ v, Δ.degree v ≤ 2) (d1 : ∀ v, M v → Δ.degree v = 1) (hI : ∀ v w, M v → M w → ¬Δ.Adj v w)
    (hT : ∀ a b c, Δ.Adj a b → Δ.Adj b c → Δ.Adj a c → False)
    (hC : ∀ u v a b, u ≠ v → a ≠ b → Δ.Adj u a → Δ.Adj u b → Δ.Adj v a → Δ.Adj v b → False) (sing : numLoose Δ ≤ 2) {f : ℕ} (ff : f = ∑ v, if M v then 1 else 0)
    (cr : Fintype.card U + 2 * f = 13) (sr : ∑ v, Δ.degree v + 4 * f = 20) :
    Nat.card {c : Δ.ConnectedComponent // IsPathPart c} = 3 ∧ (∀ c : Δ.ConnectedComponent, ¬IsPathPart c → ∃ k, 5 ≤ k ∧ k ≤ 9 ∧ Nonempty (c.toSimpleGraph ≃g SimpleGraph.cycleGraph k)) ∧
    (∀ c c' : Δ.ConnectedComponent, ¬IsPathPart c → ¬IsPathPart c' → c = c') ∧ (∀ v, M v → IsPathPart (Δ.connectedComponentMk v)) ∧
    Code ((univ.filter fun c : Δ.ConnectedComponent => IsPathPart c).val.map fun c : Δ.ConnectedComponent => (Fintype.card c, (univ.filter fun v : c => M v.1).card))
      (∑ c ∈ univ.filter (fun c : Δ.ConnectedComponent => ¬IsPathPart c), Fintype.card c) := by
  obtain ⟨p1, p2, p3, p4⟩ := parts (Δ := Δ) d2 hT hC sing (by omega) (by omega)
  -- degree sums of the components
  have sp : ∀ c : Δ.ConnectedComponent, IsPathPart c → ∑ v : c, Δ.degree v.1 + 2 = 2 * Fintype.card c := by
    intro c ⟨m, ⟨e⟩⟩
    have := (sum_path e).1
    rw [← this]; congr 1
    exact sum_congr rfl fun v _ => by rw [part_degree c v]
  have scy : ∀ c : Δ.ConnectedComponent, ¬IsPathPart c → ∑ v : c, Δ.degree v.1 = 2 * Fintype.card c := by
    intro c hc
    obtain ⟨m, ⟨e⟩⟩ := (path_or_cycle c.connected_toSimpleGraph fun v => by rw [part_degree]; exact d2 v.1).resolve_left hc
    have := (sum_cycle e).1
    rw [← this]
    exact sum_congr rfl fun v _ => by rw [part_degree c v]
  let a : Δ.ConnectedComponent → ℕ := fun c => (univ.filter fun v : c => M v.1).card
  have sa : ∀ c : Δ.ConnectedComponent, ∑ v : c, Δ.degree v.1 + a c ≤ 2 * Fintype.card c := by
    intro c
    simp only [a]; rw [card_filter, ← sum_add_distrib, mul_comm, ← card_univ, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    split_ifs with q
    · rw [d1 v.1 q]
    · exact d2 v.1
  have a0 : ∀ c, ¬IsPathPart c → a c = 0 := fun c hc => by have := sa c; have := scy c hc; omega
  have a2 : ∀ c, IsPathPart c → a c ≤ 2 := fun c hc => by have := sa c; have := sp c hc; omega
  have an : ∀ c : Δ.ConnectedComponent, a c ≤ Fintype.card c - 1 := by
    intro c
    have lt : a c < Fintype.card c := by
      rw [← card_univ]
      refine card_lt_card (filter_ssubset.2 ?_)
      obtain ⟨v, hv⟩ := c.nonempty_supp
      by_cases q : M v
      · obtain ⟨w, hw⟩ := (Δ.degree_pos_iff_exists_adj v).1 (by rw [d1 v q]; norm_num)
        exact ⟨⟨w, c.mem_supp_of_adj_mem_supp hv hw⟩, mem_univ _, fun k => hI v w q k hw⟩
      · exact ⟨⟨v, hv⟩, mem_univ _, q⟩
    omega
  have n1 : ∀ c : Δ.ConnectedComponent, 1 ≤ Fintype.card c := fun c => Fintype.card_pos_iff.2 c.nonempty_supp.to_subtype
  have tn : ∑ c : Δ.ConnectedComponent, Fintype.card c = Fintype.card U := by
    have := sum_parts (Δ := Δ) fun _ => 1
    simp only [sum_const, smul_eq_mul, mul_one, card_univ] at this
    exact this.symm
  have ta : ∑ c, a c = f := by
    have := sum_parts (Δ := Δ) fun v => if M v then 1 else 0
    rw [ff, this]; exact sum_congr rfl fun c _ => card_filter _ _
  refine ⟨p1, p2, p3, fun v hv => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra k
    have := a0 _ k
    rw [card_eq_zero, filter_eq_empty_iff] at this
    exact this (x := ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩) (mem_univ _) hv
  · rw [Multiset.card_map, card_val, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact p1
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
    have hc := (mem_filter.1 (Finset.mem_def.2 hc)).2
    exact ⟨n1 c, le_min (a2 c hc) (an c)⟩
  · rcases (univ.filter fun c : Δ.ConnectedComponent => ¬IsPathPart c).eq_empty_or_nonempty with e | ⟨c, hc⟩
    · left; rw [e, sum_empty]
    · right
      have e : (univ.filter fun c : Δ.ConnectedComponent => ¬IsPathPart c) = {c} :=
        eq_singleton_iff_unique_mem.2 ⟨hc, fun d hd => p3 d c (mem_filter.1 hd).2 (mem_filter.1 hc).2⟩
      rw [e, sum_singleton]
      obtain ⟨k, k5, k9, ⟨i⟩⟩ := p2 c (mem_filter.1 hc).2
      rw [Fintype.card_congr i.toEquiv, Fintype.card_fin]; exact ⟨k5, k9⟩
  · rw [Multiset.map_map]
    change ∑ c ∈ univ.filter (fun c : Δ.ConnectedComponent => IsPathPart c), (Fintype.card c + 2 * a c) + _ = 13
    have e1 := sum_filter_add_sum_filter_not univ (fun c : Δ.ConnectedComponent => IsPathPart c) fun c => Fintype.card c
    have e2 := sum_filter_add_sum_filter_not univ (fun c : Δ.ConnectedComponent => IsPathPart c) a
    rw [sum_eq_zero (s := univ.filter fun c : Δ.ConnectedComponent => ¬IsPathPart c) fun c hc => a0 c (mem_filter.1 hc).2, ta] at e2
    rw [tn] at e1
    rw [sum_add_distrib, ← mul_sum]
    omega
  · rw [Multiset.count_map, ← filter_val, card_val]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at p4
    refine (card_le_card fun c hc => ?_).trans p4
    have := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [Nat.card_eq_fintype_card]; have q : Fintype.card c = 1 := (congrArg Prod.fst this).symm
    convert q

set_option maxHeartbeats 2000000 in
theorem shape2 (h3 : ∀ v, Γ.degree v ≤ 3) (h13 : Fintype.card W = 13) (hs : ∑ v, Γ.degree v = 20)
    (hT : ∀ a b c, Γ.Adj a b → Γ.Adj b c → Γ.Adj a c → False)
    (hC : ∀ u v a b, u ≠ v → a ≠ b → Γ.Adj u a → Γ.Adj u b → Γ.Adj v a → Γ.Adj v b → False)
    (hl : numLoose Γ ≤ 2) (hI : ∀ v w, Γ.degree v = 3 → Γ.degree w = 3 → ¬Γ.Adj v w)
    (h : Pair Γ g g') : Shape2 Γ g g' := by
  let R := Rest2 Γ g g'
  let Δ := rest2 Γ g g'
  have dg : ∀ v : R, Δ.degree v + (if Γ.degree v = 3 then 2 else 0) = Γ.degree v := h.degree
  have d2 : ∀ v : R, Δ.degree v ≤ 2 := fun v => by have := dg v; have := h3 v; split_ifs at * <;> omega
  have d1 : ∀ v : R, Γ.degree v = 3 → Δ.degree v = 1 := fun v hv => by have := dg v; rw [if_pos hv, hv] at this; omega
  obtain ⟨f, fd⟩ : ∃ f, f = (univ.filter fun v => Γ.degree v = 3).card := ⟨_, rfl⟩
  have gone : (univ.filter fun w => ¬w ∈ R) = (univ.filter fun v => Γ.degree v = 3).image g ∪ (univ.filter fun v => Γ.degree v = 3).image g' := by
    ext w
    simp only [R, Rest2, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, not_not, mem_union, mem_image]
    constructor
    · rintro ⟨v, hv, e | e⟩
      exacts [Or.inl ⟨v, hv, e⟩, Or.inr ⟨v, hv, e⟩]
    · rintro (⟨v, hv, e⟩ | ⟨v, hv, e⟩)
      exacts [⟨v, hv, Or.inl e⟩, ⟨v, hv, Or.inr e⟩]
  have cg : (univ.filter fun w => ¬w ∈ R).card = 2 * f := by
    rw [gone, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, fd, two_mul]
    · intro v hv w hw e; exact inj h.two (mem_filter.1 hv).2 (mem_filter.1 hw).2 e
    · intro v hv w hw e; exact inj h.one (mem_filter.1 hv).2 (mem_filter.1 hw).2 e
    · rw [disjoint_left]; intro w h1 h2
      obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
      obtain ⟨u, hu, e⟩ := mem_image.1 h2
      have hv := (mem_filter.1 hv).2
      have := only h.two (mem_filter.1 hu).2 (e.symm ▸ (h.one v hv).1)
      subst this; exact h.ne v hv e.symm
  have cr : Fintype.card R + 2 * f = 13 := by rw [Fintype.card_subtype, ← cg, card_filter_add_card_filter_not, card_univ, h13]
  have ff : f = ∑ v : R, if Γ.degree v.1 = 3 then 1 else 0 := by
    rw [fd, ← card_filter]
    symm
    refine card_bij (fun v _ => v.1) (fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩) (fun _ _ _ _ => Subtype.ext) fun v hv =>
      ⟨⟨v, h.mem (mem_filter.1 hv).2⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩, rfl⟩
  have sr : ∑ v : R, Δ.degree v + 4 * f = 20 := by
    have e1 : ∑ v : R, Δ.degree v + 2 * f = ∑ v : R, Γ.degree v.1 := by
      rw [ff, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := dg v; split_ifs at * <;> omega
    have e2 : ∑ v : R, Γ.degree v.1 = ∑ v ∈ univ.filter (fun w => w ∈ R), Γ.degree v := by
      rw [← sum_subtype (univ.filter fun w => w ∈ R) (by simp) fun v => Γ.degree v]
    have e3 := sum_filter_add_sum_filter_not univ (fun w => w ∈ R) fun v => Γ.degree v
    have e4 : ∑ v ∈ univ.filter (fun w => ¬w ∈ R), Γ.degree v = 2 * f := by
      rw [← cg, card_eq_sum_ones]
      refine sum_congr rfl fun v hv => ?_
      rw [gone, mem_union, mem_image, mem_image] at hv
      rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact (h.one u (mem_filter.1 hu).2).2
      · exact (h.two u (mem_filter.1 hu).2).2
    omega
  have sing : numLoose Δ ≤ 2 := by
    refine le_trans (card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_) fun _ _ _ _ => Subtype.ext) hl
    have d0 : Δ.degree v = 0 := by convert (mem_filter.1 hv).2
    have := dg v
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    change Γ.degree v.1 = 0
    split_ifs at this <;> omega
  obtain ⟨p1, p2, p3, p4, p5⟩ := code_of (Δ := Δ) (fun v => Γ.degree v.1 = 3) d2 d1 (fun v w => hI v.1 w.1) (fun a b c h1 h2 h3 => hT a.1 b.1 c.1 h1 h2 h3)
    (fun u v a b h1 h2 => hC u.1 v.1 a.1 b.1 (fun e => h1 (Subtype.ext e)) fun e => h2 (Subtype.ext e)) sing (by convert ff) cr sr
  refine ⟨p1, p2, p3, fun v hv => ⟨h.mem hv, d1 ⟨v, h.mem hv⟩ hv, p4 ⟨v, h.mem hv⟩ hv⟩, hI, ?_⟩
  unfold code
  convert p5

/-- **The shapes of 094e.** -/
theorem shapes (H : ThirteenBases) (C : Cost046f) (R : Runs094) (R' : Runs094b) (T : SlidingBasis.TwoPendants) : Shapes := by
  intro V _ x h
  refine ⟨?_, fun g g' hg => ?_⟩
  · have : ∀ F, ∃ B B', (bg (orthGraph x)).degree F = 3 → ((bg (orthGraph x)).Adj F B ∧ (bg (orthGraph x)).degree B = 1) ∧
        ((bg (orthGraph x)).Adj F B' ∧ (bg (orthGraph x)).degree B' = 1) ∧ B ≠ B' := fun F => by
      by_cases hF : (bg (orthGraph x)).degree F = 3
      · obtain ⟨B, hB, B', hB', n⟩ := one_lt_card.1 (T V x h F ((h.full_iff F).1 hF))
        exact ⟨B, B', fun _ => ⟨(mem_filter.1 hB).2, (mem_filter.1 hB').2, n⟩⟩
      · exact ⟨F, F, fun h => absurd h hF⟩
    choose g g' hg using this
    exact ⟨g, g', fun v hv => (hg v hv).1, fun v hv => (hg v hv).2.1, fun v hv => (hg v hv).2.2⟩
  · have hl := atMostTwoLoose H C R V x h
    rw [← h.numLoose] at hl
    exact shape2 h.le_three h.card_bas h.sum_degree (bg_triangle h.thin h.once_or_twice) (bg_square h.thin h.once_or_twice) hl (flat_apart H C R R' h) hg

/-- **097g at order 29 without 094e as a hypothesis.** -/
theorem atMostFive (H : ThirteenBases) (C : Cost046f) (R : Runs094) (R' : Runs094b) (R'' : Run094c) (Q : Runs094e) (L : SlidingBasis.AtLeast26) (D : SlidingBasis.TwoInteriors)
    (S : SlidingBasis.Runs) : SlidingBasis.AtMostFive := SlidingBasis.atMostFive H L D S (twoPendants H C R R' R'' Q)

end PendantPairs
