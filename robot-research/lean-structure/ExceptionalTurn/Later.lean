import ExceptionalTurn.Thirty

/-! # 057v: main theorems.  The only hypothesis is `LocalScores` (sections 2, 3, 6 of 057v), and only where it is written. -/

open scoped InnerProductSpace
open TriangleRules Classical

namespace ExceptionalTurn

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- **(6), general form**, no hypothesis. -/
theorem duplicates (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (X : Finset ((_ : Finset V) × V))
    (hX : X ⊆ T.sigma fun A => A)
    (h : ∀ o ∈ X, ∃ A', (⟨A', o.2⟩ : (_ : Finset V) × V) ∉ X ∧ A' ∈ T ∧ o.2 ∈ A' ∧
      TwoAverages.marks x T A' o.2 = TwoAverages.marks x T o.1 o.2) :
    ∑ o ∈ X, (TwoAverages.marks x T o.1 o.2).card ≤ TwoAverages.repeats x T := dup_general hx hT X hX h

/-- **`b ≤ 4`**, no hypothesis; `T` of any size with at most four repeated occurrences. -/
theorem b_le_four (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (h4 : 3 * T.card ≤ (T.biUnion id).card + 4) :
    bb x T ≤ 4 := b_le hx hT h4

/-- **(1)** from the local estimates. -/
theorem inequality_one : LocalScores → InequalityOne := inequalityOne

/-- **At least 36 contacts** from the local estimates. -/
theorem thirty_six : LocalScores → ThirtySix := thirtySix

end ExceptionalTurn
