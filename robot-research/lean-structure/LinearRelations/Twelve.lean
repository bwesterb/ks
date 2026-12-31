import SevenApart.Statement

/-! # Twelve vertices, no triangle, no ring of four, three neighbours each: five of them without an edge (049h, section 3) -/

open SevenApart

namespace LinearRelations

variable {W : Type*} [Fintype W] {G : SimpleGraph W}

/-- **The graph argument for six pairs.** -/
theorem five_independent (h12 : Fintype.card W = 12) (hG : NoSquare G) (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    (deg : ∀ v, ∃ s : Finset W, s.card = 3 ∧ ∀ w ∈ s, G.Adj v w) :
    ∃ s : Finset W, s.card = 5 ∧ ∀ v ∈ s, ∀ w ∈ s, ¬G.Adj v w := by
  classical
  have adj : ∀ v w, w ∈ G.neighborFinset v ↔ G.Adj v w := fun v w => G.mem_neighborFinset v w
  have d3 : ∀ v, 3 ≤ (G.neighborFinset v).card := fun v => by
    obtain ⟨s, h, hs⟩ := deg v
    rw [← h]; exact Finset.card_le_card fun w hw => (adj v w).2 (hs w hw)
  let ch : W → W → Finset W := fun v a => (G.neighborFinset a).erase v
  have mch : ∀ v a w, w ∈ ch v a ↔ w ≠ v ∧ G.Adj a w := fun v a w => by rw [Finset.mem_erase, adj]
  have c2 : ∀ v a, G.Adj v a → 2 ≤ (ch v a).card := fun v a h => by
    rw [Finset.card_erase_of_mem ((adj a v).2 h.symm)]; have := d3 a; omega
  let U : W → Finset W := fun v => (G.neighborFinset v).biUnion (ch v)
  have dis : ∀ v, (G.neighborFinset v : Set W).PairwiseDisjoint (ch v) := fun v a ha a' ha' hne => by
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨n1, e1⟩ := (mch _ _ _).1 h1
    obtain ⟨-, e2⟩ := (mch _ _ _).1 h2
    exact hG v a w a' n1.symm hne ((adj _ _).1 ha) e1 e2.symm ((adj _ _).1 ha').symm
  have Uc : ∀ v, 2 * (G.neighborFinset v).card ≤ (U v).card := fun v => by
    rw [Finset.card_biUnion (dis v), mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun a ha => c2 v a ((adj _ _).1 ha)
  have NU : ∀ v, Disjoint (G.neighborFinset v) (U v) := fun v => by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.1 h2
    exact tri v a w ((adj _ _).1 ha) ((mch _ _ _).1 hw).2 ((adj _ _).1 h1).symm
  have vN : ∀ v, v ∉ G.neighborFinset v ∪ U v := fun v h => by
    rcases Finset.mem_union.1 h with h | h
    · exact G.loopless.irrefl v ((adj _ _).1 h)
    · obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.1 h
      exact ((mch _ _ _).1 hw).1 rfl
  have tot : ∀ v, (insert v (G.neighborFinset v ∪ U v)).card = 1 + (G.neighborFinset v).card + (U v).card := fun v => by
    rw [Finset.card_insert_of_notMem (vN v), Finset.card_union_of_disjoint (NU v)]; ring
  have le12 : ∀ s : Finset W, s.card ≤ 12 := fun s => h12 ▸ Finset.card_le_univ s
  -- every vertex has exactly three neighbours
  have e3 : ∀ v, (G.neighborFinset v).card = 3 := fun v => by
    have := d3 v; have := Uc v; have := tot v; have := le12 (insert v (G.neighborFinset v ∪ U v)); omega
  have e2 : ∀ v a, G.Adj v a → (ch v a).card = 2 := fun v a h => by
    rw [Finset.card_erase_of_mem ((adj a v).2 h.symm), e3]
  obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  have u6 : (U v).card = 6 := by
    rw [Finset.card_biUnion (dis v), Finset.sum_congr rfl fun a ha => e2 v a ((adj _ _).1 ha), Finset.sum_const, e3]; rfl
  obtain ⟨w, w', hne, hR⟩ := Finset.card_eq_two.1 (show (insert v (G.neighborFinset v ∪ U v))ᶜ.card = 2 by
    rw [Finset.card_compl, tot, e3, u6, h12])
  have out : ∀ z, z = w ∨ z = w' → z ≠ v ∧ ¬G.Adj v z ∧ ∀ a, G.Adj v a → ¬G.Adj a z := by
    intro z hz
    have : z ∈ (insert v (G.neighborFinset v ∪ U v))ᶜ := by rw [hR]; simpa using hz
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_union, not_or, not_or] at this
    exact ⟨this.1, fun h => this.2.1 ((adj _ _).2 h), fun a ha h =>
      this.2.2 (Finset.mem_biUnion.2 ⟨a, (adj _ _).2 ha, (mch _ _ _).2 ⟨this.1, h⟩⟩)⟩
  have ow := out w (Or.inl rfl)
  have ow' := out w' (Or.inr rfl)
  have NN : ∀ a a', G.Adj v a → G.Adj v a' → ¬G.Adj a a' := fun a a' h h' e => tri v a a' h e h'.symm
  by_cases ww : G.Adj w w'
  · -- the two are joined: `w` misses both children of some neighbour `a` of `v`
    obtain ⟨a, ha, hch⟩ : ∃ a, G.Adj v a ∧ ∀ c ∈ ch v a, ¬G.Adj w c := by
      by_contra hcon
      push Not at hcon
      have ex : ∀ a, ∃ c, G.Adj v a → c ∈ ch v a ∧ G.Adj w c := fun a => by
        by_cases h : G.Adj v a
        · obtain ⟨c, h1, h2⟩ := hcon a h; exact ⟨c, fun _ => ⟨h1, h2⟩⟩
        · exact ⟨v, fun h' => absurd h' h⟩
      choose f hf using ex
      have inj : Set.InjOn f (G.neighborFinset v) := fun a ha a' ha' e => by
        by_contra hne
        have h1 := (hf a ((adj _ _).1 ha)).1
        rw [e] at h1
        exact Finset.disjoint_left.1 (dis v ha ha' hne) h1 (hf a' ((adj _ _).1 ha')).1
      have nw : w' ∉ (G.neighborFinset v).image f := fun h => by
        obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
        have ha := (adj _ _).1 ha
        exact ow'.2.2 a ha (e ▸ ((mch _ _ _).1 (hf a ha).1).2)
      have := Finset.card_le_card (show insert w' ((G.neighborFinset v).image f) ⊆ G.neighborFinset w from fun z hz => by
        rw [adj]
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ww
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz; exact (hf a ((adj _ _).1 ha)).2)
      rw [Finset.card_insert_of_notMem nw, Finset.card_image_of_injOn inj, e3, e3] at this
      omega
    refine ⟨insert w (ch v a ∪ (G.neighborFinset v).erase a), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint, e2 v a ha, Finset.card_erase_of_mem ((adj _ _).2 ha), e3]
      · exact (NU v).symm.mono (fun z hz => Finset.mem_biUnion.2 ⟨a, (adj _ _).2 ha, hz⟩) (Finset.erase_subset _ _)
      · rw [Finset.mem_union, not_or]
        exact ⟨fun h => ow.2.2 a ha ((mch _ _ _).1 h).2, fun h => ow.2.1 ((adj _ _).1 (Finset.mem_of_mem_erase h))⟩
    · have cn : ∀ c ∈ ch v a, ∀ a' ∈ (G.neighborFinset v).erase a, ¬G.Adj c a' := fun c hc a' ha' e => by
        obtain ⟨h1, h2⟩ := (mch _ _ _).1 hc
        obtain ⟨h3, h4⟩ := Finset.mem_erase.1 ha'
        exact hG v a c a' h1.symm h3.symm ha h2 e ((adj _ _).1 h4).symm
      have cc : ∀ c ∈ ch v a, ∀ c' ∈ ch v a, ¬G.Adj c c' := fun c hc c' hc' e =>
        tri a c c' ((mch _ _ _).1 hc).2 e ((mch _ _ _).1 hc').2.symm
      have wa : ∀ a' ∈ (G.neighborFinset v).erase a, ¬G.Adj w a' := fun a' ha' e =>
        ow.2.2 a' ((adj _ _).1 (Finset.mem_of_mem_erase ha')) e.symm
      intro p hp q hq
      rw [Finset.mem_insert, Finset.mem_union] at hp hq
      rcases hp with rfl | hp | hp <;> rcases hq with rfl | hq | hq
      · exact G.loopless.irrefl _
      · exact hch q hq
      · exact wa q hq
      · exact fun e => hch p hp e.symm
      · exact cc p hp q hq
      · exact cn p hp q hq
      · exact fun e => wa p hp e.symm
      · exact fun e => cn q hq p hp e.symm
      · exact NN p q ((adj _ _).1 (Finset.mem_of_mem_erase hp)) ((adj _ _).1 (Finset.mem_of_mem_erase hq))
  · refine ⟨insert w (insert w' (G.neighborFinset v)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, e3]
      · exact fun h => ow'.2.1 ((adj _ _).1 h)
      · rw [Finset.mem_insert, not_or]; exact ⟨hne, fun h => ow.2.1 ((adj _ _).1 h)⟩
    · intro p hp q hq
      rw [Finset.mem_insert, Finset.mem_insert, adj] at hp hq
      rcases hp with rfl | rfl | hp <;> rcases hq with rfl | rfl | hq
      · exact G.loopless.irrefl _
      · exact ww
      · exact fun e => ow.2.2 q hq e.symm
      · exact fun e => ww e.symm
      · exact G.loopless.irrefl _
      · exact fun e => ow'.2.2 q hq e.symm
      · exact ow.2.2 p hp
      · exact ow'.2.2 p hp
      · exact NN p q hp hq

end LinearRelations
