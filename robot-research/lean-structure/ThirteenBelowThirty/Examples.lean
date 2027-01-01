import ThirteenBelowThirty.Main

/-! # Controls -/

open TwelveOff29 (Numbers)

namespace ThirteenBelowThirty.Examples

/-- The sums of the table of 087g. -/
theorem sums : 166005 + 0 + 3802511 + 767186 + 0 + 3414899 + 3401388 + 461522 = 12013511 ∧ 511204 + 48337344 + 225592 + 782255098 + 81819685 + 8172933 = 921321856 ∧
    359960 + 33514810 + 0 + 539533228 + 56445551 + 5523415 = 635376964 := by decide

/-- The root on a path of three vertices: the middle is vertex 1, its neighbours are 0 and 2, and the path 0 - 1 - 2 has such a root. -/
theorem root_three : Root (SimpleGraph.fromRel fun i j : Fin 3 => i.1 + 1 = j.1) 1 0 2 := by
  have adj : ∀ i j : Fin 3, (SimpleGraph.fromRel fun i j : Fin 3 => i.1 + 1 = j.1).Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => h.2, fun h => ⟨fun e => by subst e; omega, h⟩⟩
  have num : Numbers (SimpleGraph.fromRel fun i j : Fin 3 => i.1 + 1 = j.1) 3 id := ⟨fun _ _ h => h, adj, fun i b _ => ⟨b, rfl⟩⟩
  refine Or.inr ⟨fun C h => ?_, 3, id, by decide, by decide, by decide, le_rfl, ⟨num, fun C => ?_⟩, rfl, rfl, rfl⟩
  · -- the component of an end contains the end, which has one neighbour
    have r : ∀ b : Fin 3, (SimpleGraph.fromRel fun i j : Fin 3 => i.1 + 1 = j.1).connectedComponentMk b = (SimpleGraph.fromRel fun i j : Fin 3 => i.1 + 1 = j.1).connectedComponentMk 0 := by
      have a : (SimpleGraph.fromRel fun i j : Fin 3 => i.1 + 1 = j.1).Adj 0 1 := (adj _ _).2 (Or.inl rfl)
      have b : (SimpleGraph.fromRel fun i j : Fin 3 => i.1 + 1 = j.1).Adj 1 2 := (adj _ _).2 (Or.inl rfl)
      intro c
      fin_cases c
      exacts [rfl, (TwelveOff29.comp_adj a).symm, (TwelveOff29.comp_adj b).symm.trans (TwelveOff29.comp_adj a).symm]
    induction C using SimpleGraph.ConnectedComponent.ind with | _ v
    have k := h 0 (r v).symm
    have e := end_degree num (i := 0) (j := 1) ((adj _ _).2 (Or.inl rfl)) fun k hk => by apply Fin.ext; simp at hk ⊢; omega
    simp only [id] at e
    omega
  · unfold TwelveOff29.size; exact (Finset.card_le_univ _).trans (by simp)

end ThirteenBelowThirty.Examples
