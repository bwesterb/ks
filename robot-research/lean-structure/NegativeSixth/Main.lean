import NegativeSixth.Final

/-! # The main theorems of 057za, with the hypotheses that remain -/

open TriangleRules
open scoped InnerProductSpace

namespace NegativeSixth

/-- **Section 2**: identity (4), `J ≤ D` with its equality case, the value at a contact, and (5) for every list of bases. -/
theorem section_two : ProductIdentity ∧ EqualityCase ∧ ContactValue ∧ InequalityFive :=
  ⟨productIdentity, equalityCase, contactValue, inequalityFive⟩

/-- **Section 1**: (3) with its exact constant is a theorem; (1) at every number of bases follows from the local estimate (2). -/
theorem section_one : InequalityThree ∧ (∀ P Q : ℝ, 0 ≤ Q → QuarterEstimate P Q → MomentBound P Q) ∧ (Two → MomentBoundOne) :=
  ⟨inequalityThree, fun _ _ hQ h => momentBound hQ h, momentBoundOne⟩

/-- **Section 3**: `E ≤ 6` from (2); (6) without a hypothesis; 39 contacts from (2), (7) and the case with a shared ray. -/
theorem section_three : (Two → SmallE) ∧ InequalitySix ∧ (Two → LocalBound → DisjointCase) ∧
    (Two → LocalBound → SharingCase → ThirtyNine) :=
  ⟨smallE, inequalitySix, disjointCase, thirtyNine⟩

end NegativeSixth
