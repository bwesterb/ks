import SevenPairs.Seven

/-! # The process of taking common perpendiculars -/

open TriangleRules OneCut LinearRelations

namespace SevenPairs

variable {V : Type} {x : V → E} {Y : Set V}

/-- `reached x Y` is the smallest set that contains `Y` and every ray at a right angle to two of its members. -/
theorem reached_least {A : Set V} (hY : Y ⊆ A)
    (hA : ∀ v, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (orthGraph x).Adj v a → (orthGraph x).Adj v b → v ∈ A) : reached x Y ⊆ A := by
  intro v hv
  induction hv with
  | start v h => exact hY h
  | perp v a b _ _ hab h₁ h₂ iha ihb => exact hA v a iha b ihb hab h₁ h₂

theorem subset_reached : Y ⊆ reached x Y := fun v h => .start v h

/-- When the process has stopped, a ray that was not reached is at a right angle to at most one ray that was. -/
theorem reached_oneInside : OneInside x (reached x Y) := fun v hv a ha b hb h₁ h₂ => by
  by_contra hab; exact hv (.perp v a b ha hb hab h₁ h₂)

theorem reached_meets (h : MeetsBases x Y) : MeetsBases x (reached x Y) := meets_mono h subset_reached

/-- **The rays reached can be put in an order**, each at a right angle to two rays of `Y` or before it. -/
theorem exists_order [Finite V] : ∃ L, Order x Y L ∧ ∀ v, v ∈ L ↔ v ∈ reached x Y ∧ v ∉ Y := by
  have sound : ∀ L, Order x Y L → ∀ v ∈ L, v ∈ reached x Y ∧ v ∉ Y := fun L hL => by
    induction hL with
    | nil => simp
    | cons v a b L hL hv hn ha hb hab h₁ h₂ ih =>
      have up : ∀ a, a ∈ Y ∨ a ∈ L → Recovered x Y a := fun a h => h.elim (.start a) fun h => (ih a h).1
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      exacts [⟨.perp w a b (up a ha) (up b hb) hab h₁ h₂, hv⟩, ih w hw]
  have grow : ∀ k L, Order x Y L → {v | v ∈ reached x Y ∧ v ∉ Y ∧ v ∉ L}.ncard = k →
      ∃ L, Order x Y L ∧ ∀ v, v ∈ L ↔ v ∈ reached x Y ∧ v ∉ Y := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro L hL hk
      by_cases hs : reached x Y ⊆ Y ∪ {v | v ∈ L}
      · exact ⟨L, hL, fun v => ⟨sound L hL v, fun h => (hs h.1).resolve_left h.2⟩⟩
      obtain ⟨v, a, ha, b, hb, hab, h₁, h₂, hv⟩ : ∃ v, ∃ a ∈ Y ∪ {v | v ∈ L}, ∃ b ∈ Y ∪ {v | v ∈ L}, a ≠ b ∧
          (orthGraph x).Adj v a ∧ (orthGraph x).Adj v b ∧ v ∉ Y ∪ {v | v ∈ L} := by
        by_contra hcon
        push Not at hcon
        exact hs (reached_least Set.subset_union_left fun v a ha b hb hab h₁ h₂ => hcon v a ha b hb hab h₁ h₂)
      rw [Set.mem_union, not_or] at hv
      have hL' : Order x Y (v :: L) := .cons v a b L hL hv.1 hv.2 ha hb hab h₁ h₂
      refine ih _ ?_ (v :: L) hL' rfl
      rw [← hk]
      refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hw.2.1, fun h => hw.2.2 (List.mem_cons_of_mem _ h)⟩, fun h => ?_⟩ (Set.toFinite _)
      exact (h ⟨(sound _ hL' v List.mem_cons_self).1, hv.1, hv.2⟩).2.2 List.mem_cons_self
  exact grow _ [] .nil rfl

/-- The complement of a set without a whole base meets every base. -/
theorem meets_compl {F : Set V} (h : ∀ a b c, (orthGraph x).Adj a b → (orthGraph x).Adj a c → (orthGraph x).Adj b c → ¬(a ∈ F ∧ b ∈ F ∧ c ∈ F)) :
    MeetsBases x Fᶜ := fun a b c h1 h2 h3 => by
  by_contra hcon
  simp only [Set.mem_compl_iff, not_or, not_not] at hcon
  exact h a b c h1 h2 h3 hcon

end SevenPairs
