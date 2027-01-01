import SlidingBasis.Choice

/-! # The theorem and the further conclusion -/

open scoped Classical
open Finset TriangleRules
open TwoThreefold (bases mul)
open LooseFull (Bas bg Full base_adj base_card base_eq)

namespace SlidingBasis

/-- Two interiors are impossible. -/
theorem not_two (R : Runs) (L : AtLeast26) {V : Type} [Fintype V] {x : V → E} {N : ℕ} {S F : Finset V} (i : Input x N 2 S F) : False := by
  have a := L V x i.critical.ks
  have b := i.family.order
  have n := i.order
  by_cases h : N = 29
  · subst h; exact R.two29full V x S F i (R.two29simple V x S F i)
  · exact R.two N (by omega) V x S F i

theorem input (H : LooseFull.ThirteenBases) {V : Type} [Fintype V] {x : V → E} (h : Family x) {S F : Finset V} (c : Choice (orthGraph x) S F) :
    Input x (Fintype.card V) (interior (orthGraph x) S F).card S F :=
  ⟨h.critical H, rfl, h, c, c.twice h.thirteen h.le_two, c.blocked h.ks, rfl⟩

/-- **The theorem of 097g.** -/
theorem oneBlocker (H : LooseFull.ThirteenBases) (L : AtLeast26) (D : TwoInteriors) (R : Runs) : OneBlocker := by
  intro V _ x h S F c
  have i := input H h c
  refine ⟨?_, i.twice, c.one⟩
  have two := D V x h.ks h.order h.thirteen.le S F c
  have n2 : (interior (orthGraph x) S F).card ≠ 2 := fun e => not_two R L (e ▸ i)
  have s := c.sum_blk h.thin
  have pos : ∀ a ∈ F, 1 ≤ blk (orthGraph x) S a := fun a ha => by
    obtain ⟨s, hs, k⟩ := i.blocked a ha
    exact card_pos.2 ⟨s, mem_filter.2 ⟨hs, k⟩⟩
  intro a ha
  have one : blk (orthGraph x) S a = 1 := by
    by_contra n
    have : ∑ _a ∈ F, 1 < ∑ a ∈ F, blk (orthGraph x) S a := sum_lt_sum pos ⟨a, ha, lt_of_le_of_ne (pos a ha) (Ne.symm n)⟩
    rw [← card_eq_sum_ones, base_card c.base] at this; omega
  obtain ⟨s, e⟩ := card_eq_one.1 one
  have ms := mem_filter.1 (e ▸ mem_singleton_self s)
  exact ⟨s, ms, fun t ht => mem_singleton.1 (e ▸ mem_filter.2 ht)⟩

/-- There are three interiors. -/
theorem three_interiors (H : LooseFull.ThirteenBases) (L : AtLeast26) (D : TwoInteriors) (R : Runs) {V : Type} [Fintype V] {x : V → E} (h : Family x) {S F : Finset V}
    (c : Choice (orthGraph x) S F) : (interior (orthGraph x) S F).card = 3 := by
  have u := (oneBlocker H L D R V x h S F c).1
  have s := c.sum_blk h.thin
  rw [sum_congr rfl fun a ha => show blk (orthGraph x) S a = 1 from card_eq_one.2 (by
    obtain ⟨b, hb, k⟩ := u a ha
    exact ⟨b, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 hb, fun t ht => k t (mem_filter.1 ht)⟩⟩), ← card_eq_sum_ones, base_card c.base] at s
  omega

variable {V : Type} [Fintype V] {x : V → E}

theorem Family.degree (h : Family x) (t : Bas (orthGraph x)) : (bg (orthGraph x)).degree t = (t.1.filter fun v => mul (orthGraph x) v = 2).card :=
  LooseFull.degree_eq h.thin h.once_or_twice t

/-- In a base with one neighbour a member of `S` lies in this neighbour. -/
theorem pendant_mem (h : Family x) {S F : Finset V} (c : Choice (orthGraph x) S F) (tw : ∀ s ∈ S, mul (orthGraph x) s = 2) {P B : Bas (orthGraph x)} (a : (bg (orthGraph x)).Adj P B)
    (d : (bg (orthGraph x)).degree B = 1) (n : B.1 ≠ F) : ∃ s ∈ S, s ∈ B.1 ∧ s ∈ P.1 := by
  obtain ⟨s, hs, sB⟩ := c.meets B.1 B.2 n
  obtain ⟨v, vP, vB⟩ := a.2
  have v2 : mul (orthGraph x) v = 2 := by
    have : 1 < mul (orthGraph x) v := by
      rw [LooseFull.mul_eq]
      exact one_lt_card.2 ⟨P.1, mem_filter.2 ⟨P.2, vP⟩, B.1, mem_filter.2 ⟨B.2, vB⟩, fun e => a.ne (Subtype.ext e)⟩
    have := h.le_two v; omega
  rw [h.degree] at d
  have : s = v := card_le_one.1 d.le s (mem_filter.2 ⟨sB, tw s hs⟩) v (mem_filter.2 ⟨vB, v2⟩)
  exact ⟨s, hs, sB, this ▸ vP⟩

/-- **Section 2**: with the two pendant neighbours of 094e the missed base is one of them, there is no other full base, and the third neighbour has degree two. -/
theorem ends (T : TwoPendants) (h : Family x) (n : Fintype.card V = 29) {S F : Finset V} (c : Choice (orthGraph x) S F) (tw : ∀ s ∈ S, mul (orthGraph x) s = 2)
    (f : HasFull (orthGraph x)) : Ends (orthGraph x) F := by
  have fl : LooseFull.Flat x := ⟨h.ks, n, h.thirteen, h.once_or_twice⟩
  set Γ := bg (orthGraph x) with hΓ
  -- at every full base the missed base is a pendant neighbour, the only one without a member
  have key : ∀ P : Bas (orthGraph x), Full (orthGraph x) P.1 → ∀ B B', Γ.Adj P B → Γ.degree B = 1 → Γ.Adj P B' → Γ.degree B' = 1 → B ≠ B' → B.1 = F ∨ B'.1 = F := by
    intro P _ B B' a d a' d' ne
    by_contra k
    rw [not_or] at k
    obtain ⟨s, hs, sB, sP⟩ := pendant_mem h c tw a d k.1
    obtain ⟨s', hs', sB', sP'⟩ := pendant_mem h c tw a' d' k.2
    by_cases e : s = s'
    · subst e
      have : 3 ≤ mul (orthGraph x) s := by
        rw [LooseFull.mul_eq, ← card_eq_three.2 ⟨P.1, B.1, B'.1, fun e => a.ne (Subtype.ext e), fun e => a'.ne (Subtype.ext e), fun e => ne (Subtype.ext e), rfl⟩]
        refine card_le_card fun t ht => ?_
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [mem_filter.2 ⟨P.2, sP⟩, mem_filter.2 ⟨B.2, sB⟩, mem_filter.2 ⟨B'.2, sB'⟩]
      have := h.le_two s; omega
    · exact c.indep s hs s' hs' (base_adj P.2 sP sP' e)
  let F₀ : Bas (orthGraph x) := ⟨F, c.base⟩
  have key2 : ∀ P : Bas (orthGraph x), Full (orthGraph x) P.1 → Γ.Adj P F₀ ∧ Γ.degree F₀ = 1 ∧ ∃ A, F₀ ≠ A ∧ Γ.Adj P A ∧ Γ.degree A = 1 := by
    intro P hP
    obtain ⟨B, hB, B', hB', ne⟩ := one_lt_card.1 (T V x fl P hP)
    obtain ⟨-, a, d⟩ := mem_filter.1 hB
    obtain ⟨-, a', d'⟩ := mem_filter.1 hB'
    rcases key P hP B B' a d a' d' ne with e | e
    · obtain rfl : B = F₀ := Subtype.ext e
      exact ⟨a, d, B', ne, a', d'⟩
    · obtain rfl : B' = F₀ := Subtype.ext e
      exact ⟨a', d', B, ne.symm, a, d⟩
  obtain ⟨P, hP, full⟩ := f
  obtain ⟨a, d, A, ne, aA, dA⟩ := key2 ⟨P, hP⟩ full
  have d3 : Γ.degree ⟨P, hP⟩ = 3 := (fl.full_iff _).2 full
  have uniq : ∀ P' : Bas (orthGraph x), Full (orthGraph x) P'.1 → P' = ⟨P, hP⟩ := fun P' h' => by
    have a' := (key2 P' h').1
    exact card_le_one.1 (by rw [← SimpleGraph.card_neighborFinset_eq_degree] at d; exact d.le) P' ((SimpleGraph.mem_neighborFinset _ _ _).2 a'.symm) _ ((SimpleGraph.mem_neighborFinset _ _ _).2 a.symm)
  obtain ⟨C, hC, hne⟩ := exists_mem_notMem_of_card_lt_card (s := {F₀, A}) (t := Γ.neighborFinset ⟨P, hP⟩) (by rw [card_pair ne, SimpleGraph.card_neighborFinset_eq_degree, d3]; norm_num)
  simp only [mem_insert, mem_singleton, not_or] at hne
  have aC := (SimpleGraph.mem_neighborFinset _ _ _).1 hC
  refine ⟨⟨P, hP⟩, F₀, A, C, rfl, full, uniq, ne, a, aA, aC, d, dA, ?_⟩
  have c3 : Γ.degree C ≠ 3 := fun e => aC.ne (uniq C ((fl.full_iff C).1 e)).symm
  have c1 : Γ.degree C ≠ 1 := fun e => by
    rcases key _ full A C aA dA aC e (Ne.symm hne.2) with k | k
    · exact ne (Subtype.ext k).symm
    · exact hne.1 (Subtype.ext k)
  have c0 : 0 < Γ.degree C := (SimpleGraph.degree_pos_iff_exists_adj _ _).2 ⟨_, aC.symm⟩
  have := fl.le_three C
  have gen : ∀ n : ℕ, n ≤ 3 → n ≠ 3 → n ≠ 1 → 0 < n → n = 2 := by omega
  exact gen _ this c3 c1 (by convert c0)

/-- **The further conclusion.** -/
theorem atMostFive (H : LooseFull.ThirteenBases) (L : AtLeast26) (D : TwoInteriors) (R : Runs) (T : TwoPendants) : AtMostFive := by
  intro V _ x h n ⟨P, hP, full⟩ I hI
  by_contra k
  obtain ⟨S, sub, six⟩ := exists_subset_card_eq (show 6 ≤ (I.filter fun v => mul (orthGraph x) v = 2).card by omega)
  have mem : ∀ s ∈ S, s ∈ I ∧ mul (orthGraph x) s = 2 := fun s hs => mem_filter.1 (sub hs)
  obtain ⟨F, c⟩ := exists_choice h.thirteen (fun s hs => (mem s hs).2) six fun v hv w hw => hI v (mem v hv).1 w (mem w hw).1
  have i := input H h c
  rw [three_interiors H L D R h c, n] at i
  exact R.three29 V x S F i (ends T h n c i.twice ⟨P, hP, full⟩)

/-- **The sliding move.** -/
theorem sliding (O : OneBlocker) : Sliding := by
  intro V _ x h S F c
  refine ⟨fun a aF a2 => ?_, fun S' F' r => ?_⟩
  · obtain ⟨B, hB, aB, n, -⟩ := LooseFull.other a2 c.base aF
    obtain ⟨S', D, y, m⟩ := c.exists_move (O V x h S F c).2.1 aF a2 hB aB n
    exact ⟨S', D, y, B, m⟩
  · have c' : Choice (orthGraph x) S' F' := by
      induction r with
      | start => exact c
      | @move S₁ F₁ S₂ F₂ a y B r m ih =>
        obtain ⟨s, -, u⟩ := (O V x h S₁ F₁ ih).1 a m.aF
        refine ih.move h.thin h.le_two m fun t ht k => ?_
        rw [u t ⟨ht, k⟩, u y ⟨m.yS, m.adj ih⟩]
    exact ⟨c', (O V x h S' F' c').1⟩

end SlidingBasis
