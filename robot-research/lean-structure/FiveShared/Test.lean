import FiveShared.Basics

/-! # The test on one side (057zzbj, section 2) -/

open TriangleRules BowTies BalancedCuts

namespace FiveShared

variable {V : Type} [DecidableEq V] {x : V → E} {S S' F : Finset V} {c d : Set V} {v : V}

theorem typ_of_loose (hx : IsRays x) {W : Finset V} (h : W ∈ loose x S S F) (k : ∀ a ∈ W, ∀ b ∈ W, ¬Orth x a b) : W ∈ typ x S F := by
  obtain ⟨hW, c, h1, h2, h3, h4⟩ := h
  refine ⟨hW, c, mkCol h1 (fun a ha b hb o => ?_) h3, h4⟩
  obtain ⟨aF, bF, -⟩ := h2 a ha b hb o
  exact k a ((h4 a aF).1 ha) b ((h4 b bF).1 hb) o

theorem loose_of (hx : IsRays x) (h : IsColouring x S' c) : word F c ∈ loose x S S' F :=
  ⟨word_sub, c, fun _ hv => h.subset hv, fun a ha b hb o => absurd o (BalancedCuts.apart hx h ha hb), fun _ ha _ hb _ hd T => meet h ha hb hd T, fun v hv => by rw [mem_word]; exact ⟨fun k => ⟨hv, k⟩, fun k => k.2⟩⟩

/-- **The opposite type is contained in `D`.** -/
theorem rest_of (hx : IsRays x) (dis : ∀ W ∈ typ x S F, W ∉ typ x S' F) {W : Finset V} (h : W ∈ typ x S' F) : W ∈ rest x S F := by
  have k : ∀ a ∈ W, ∀ b ∈ W, ¬Orth x a b := by
    obtain ⟨hW, d, hd, e⟩ := h
    exact fun a ha b hb => BalancedCuts.apart hx hd ((e a (hW ha)).2 ha) ((e b (hW hb)).2 hb)
  exact ⟨⟨h.1, fun a ha b hb _ _ => k a ha b hb⟩, fun l => dis W (typ_of_loose hx l k) h⟩

/-- **The opposite type is contained in `U`.** -/
theorem upper_of (hx : IsRays x) (dis : ∀ W ∈ typ x S F, W ∉ typ x S' F) {W : Finset V} (h : W ∈ typ x S' F) : W ∈ upper x S F (bare x S' F) := fun _ hN =>
  rest_of hx dis (typ_clear hx (fun v hv => (mem_bare.1 (hN hv)).2) h)

theorem real_of (hx : IsRays x) : SevenAndThree.RealRays x := ⟨hx.ne_zero, fun v w h => hx.not_parallel v w h⟩

/-- A colouring of the family `only x S` in the sense of the library ThreeColours. -/
theorem col_of_graph {c : Finset S} (hx : IsRays x) (h : ThreeColours.IsColouring (orthGraph (only x S)) c) : IsColouring x S (Subtype.val '' (c : Set S)) := by
  refine mkCol ?_ ?_ fun a ha b hb d hd T => ?_
  · rintro _ ⟨a, -, rfl⟩; exact a.2
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ o
    exact h.apart a ha b hb ⟨fun e => hx.ne_of_orth o (congrArg _ e), o⟩
  · have ab := hx.ne_of_orth T.1
    have ad := hx.ne_of_orth T.2.1
    have bd := hx.ne_of_orth T.2.2
    have adj : ∀ {a b : V} {ha : a ∈ S} {hb : b ∈ S}, a ≠ b → Orth x a b → (orthGraph (only x S)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun n o => ⟨fun e => n (congrArg Subtype.val e), o⟩
    obtain ⟨v, hv, vc⟩ := h.meets {⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩} (SimpleGraph.is3Clique_triple_iff.2 ⟨adj ab T.1, adj ad T.2.1, adj bd T.2.2⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [Or.inl ⟨_, vc, rfl⟩, Or.inr (Or.inl ⟨_, vc, rfl⟩), Or.inr (Or.inr ⟨_, vc, rfl⟩)]

/-- The odd cover, as words on the marks. -/
theorem odd_words (ho : EqualPairs.OddThrough18) (hx : IsRays x) (hS : S.card ≤ 18) (hF : F ⊆ S) : ∃ L : List (Finset V), Odd L.length ∧ (∀ W ∈ L, W ∈ typ x S F) ∧ ∀ v ∈ F, Odd (EqualPairs.times L v) := by
  obtain ⟨n, hn, L, hL, hc, ht⟩ := ho S (only x S) (real_of (isRays_only hx S)) (by rwa [Fintype.card_coe])
  refine ⟨L.map fun c : Finset S => word F (Subtype.val '' (c : Set S)), by rwa [List.length_map, hL], fun W hW => ?_, fun v hv => ?_⟩
  · obtain ⟨c, hcL, rfl⟩ := List.mem_map.1 hW
    exact word_typ (col_of_graph hx (hc c hcL))
  · have := ht ⟨v, hF hv⟩
    convert this using 1
    rw [EqualPairs.times, EqualPairs.times, List.countP_map]
    refine List.countP_congr fun c _ => ?_
    simp only [Function.comp, decide_eq_true_eq, mem_word, hv, true_and]
    exact ⟨fun ⟨w, hw, e⟩ => by rwa [show w = ⟨v, hF hv⟩ from Subtype.ext e] at hw, fun h => ⟨_, h, rfl⟩⟩

/-- **Three words of a side**: they partition the covered marks and are zero on the others; or all marks are covered and every singleton occurs. -/
theorem three_words (I : Inputs) (hx : IsRays x) (hS : S.card ≤ 18) (hF : F ⊆ S) (h4 : F.card ≤ 4) :
    (∃ W : Fin 3 → Finset V, (∀ i, W i ∈ typ x S F ∧ Disjoint (W i) (bare x S F)) ∧ ∀ v ∈ F, v ∉ bare x S F → ∃! i, v ∈ W i) ∨ bare x S F = ∅ ∧ ∀ v ∈ F, {v} ∈ typ x S F := by
  have c18 : (core x S).card ≤ 18 := (Finset.card_le_card core_sub).trans hS
  have T0 : F \ bare x S F ⊆ core x S := fun v hv => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hv
    exact mem_core.2 ⟨hF a, by by_contra k; exact b (mem_bare.2 ⟨a, k⟩)⟩
  have done : Thrice x (core x S) (F \ bare x S F) ∅ → ∃ W : Fin 3 → Finset V, (∀ i, W i ∈ typ x S F ∧ Disjoint (W i) (bare x S F)) ∧ ∀ v ∈ F, v ∉ bare x S F → ∃! i, v ∈ W i := by
    rintro ⟨c, c1, c2, c3⟩
    refine ⟨fun i => word F (c i), fun i => ⟨word_typ (of_core hx (c1 i)), Finset.disjoint_left.2 fun v hv k => (mem_bare.1 k).2 (mem_core.1 ((c1 i).subset (mem_word.1 hv).2)).2⟩, fun v hv k => ?_⟩
    have vT := Finset.mem_sdiff.2 ⟨hv, k⟩
    obtain ⟨i, hi⟩ := c2 v vT
    exact ⟨i, mem_word.2 ⟨hv, hi⟩, fun j hj => c3 v (Or.inl vT) j i (mem_word.1 hj).2 hi⟩
  by_cases small : (F \ bare x S F).card ≤ 3
  · exact Or.inl (done (marks_covered I.colours I.four hx core_covered c18 T0 small (by simpa using small.trans (by omega))))
  · have e : F \ bare x S F = F := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
    have h0 : bare x S F = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      have := e.symm ▸ (mem_bare.1 hv).1
      exact (Finset.mem_sdiff.1 this).2 hv
    have F4 : F.card = 4 := by rw [e] at small; omega
    rw [e] at T0
    by_cases b : BodyDiagonals x (core x S) F
    · refine Or.inr ⟨h0, fun v hv => ?_⟩
      obtain ⟨c, hc, vc⟩ := one (zero20 I.searches) hx (c18.trans (by norm_num)) (T0 hv)
      exact single_typ hv (of_core hx hc) vc fun w hw n k => n (diagonals_apart hx b hc hw hv k vc)
    · exact Or.inl (done (by rw [e]; exact (four_marks I.colours I.four hx core_covered c18 T0 F4).2 b))

/-- **Section 2**: every side passes all tests. -/
theorem tests_of (I : Inputs) (hx : IsRays x) (hS : S'.card ≤ 18) (hF : F ⊆ S') (h4 : F.card ≤ 4) (dis : ∀ W ∈ typ x S F, W ∉ typ x S' F)
    (del : ∀ v ∈ S, v ∉ F → ∃ W, W ∈ typ x (S.erase v) F ∧ W ∈ typ x S' F) : Tests x S F (bare x S' F) := by
  have h19 : S'.card ≤ 19 := hS.trans (by norm_num)
  refine ⟨fun v hv => ?_, fun v hv w hw => ?_, ?_, ?_, fun v hv n => ?_⟩
  · obtain ⟨c, hc, vc⟩ := one (zero20 I.searches) hx h19 (hF hv)
    exact ⟨_, upper_of hx dis (word_typ hc), mem_word.2 ⟨hv, vc⟩⟩
  · obtain ⟨c, hc, k1, k2⟩ := two_zero (zero20 I.searches) (zeros20 I.searches) hx h19 (hF hv) (hF hw)
    exact ⟨_, upper_of hx dis (word_typ hc), fun k => k1 (mem_word.1 k).2, fun k => k2 (mem_word.1 k).2⟩
  · obtain ⟨L, h1, h2, h3⟩ := odd_words I.odd hx hS hF
    exact ⟨L, h1, fun W hW => upper_of hx dis (h2 W hW), h3⟩
  · rcases three_words I hx hS hF h4 with ⟨W, h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨W, fun i => ⟨upper_of hx dis (h1 i).1, (h1 i).2⟩, h2⟩
    · exact Or.inr ⟨h1, fun v hv => upper_of hx dis (h2 v hv)⟩
  · obtain ⟨W, ⟨hW, c, hc, e⟩, h2⟩ := del v hv n
    refine ⟨W, ?_, rest_of hx dis h2⟩
    have := loose_of (S := S) (F := F) hx hc
    rwa [show word F c = W from Finset.ext fun w => by rw [mem_word]; exact ⟨fun k => (e w k.1).1 k.2, fun k => ⟨hW k, (e w (hW k)).2 k⟩⟩] at this

end FiveShared
