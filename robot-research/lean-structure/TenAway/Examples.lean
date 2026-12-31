import TenAway.Main
import FourTrees.Main

/-! # The searches written out, the use in `FourTrees`, and a control -/

open Classical TriangleRules
open TwoThreefold (bases mul Twelve)
open FrameRings IntegralTurns

namespace TenAway

/-- The inputs of 056v, 057zh and 056x written out as in `FlatTwelve.flat'`: then what is left are searches and tables, and the texts 056o, 056z, 056bm, 057k. -/
theorem earlier_of (S₆ : SixUntouched.SixSearch) (E₆ : SixUntouched.Earlier) (S₇ : SevenApart30.SevenSearch) (S₃ : TwoThreefold.HighSearch)
    (T : ThreeStars.CentreTable) (D : TwoHighStars.DoubleSearch) (O : FlatTwelve.NoThreeTwoTwo) (Z : ActiveProblem.NoExtraThreeTwo) (N : NineTransfer.Searches)
    (X : NineTransfer.ExternalNine) (W : ThreeWings.WingSearch) (B : LastPattern.EightBound) : FlatTwelve.Earlier :=
  ⟨TwoHighStars.atMostOne E₆.interiors S₇ S₃ T D, O, Z, SixUntouched.loadBound S₆ E₆, N, X, W, E₆.interiors, B⟩

/-- **The rule of ten from the searches written out.** -/
theorem rule_of_ten' (Q : FourCalculations) (L : ExceptLastCase) (S₆ : SixUntouched.SixSearch) (E₆ : SixUntouched.Earlier) (S₇ : SevenApart30.SevenSearch)
    (S₃ : TwoThreefold.HighSearch) (T : ThreeStars.CentreTable) (D : TwoHighStars.DoubleSearch) (O : FlatTwelve.NoThreeTwoTwo) (Z : ActiveProblem.NoExtraThreeTwo)
    (N : NineTransfer.Searches) (X : NineTransfer.ExternalNine) (W : ThreeWings.WingSearch) (B : LastPattern.EightBound) : RuleOfTen :=
  rule_of_ten ⟨Q, L, E₆.twelve, earlier_of S₆ E₆ S₇ S₃ T D O Z N X W B⟩

/-- **`TwentySeven` from the searches written out.** -/
theorem twentySeven' (Q : FourCalculations) (S₆ : SixUntouched.SixSearch) (E₆ : SixUntouched.Earlier) (S₇ : SevenApart30.SevenSearch)
    (S₃ : TwoThreefold.HighSearch) (T : ThreeStars.CentreTable) (D : TwoHighStars.DoubleSearch) (O : FlatTwelve.NoThreeTwoTwo) (Z : ActiveProblem.NoExtraThreeTwo)
    (N : NineTransfer.Searches) (X : NineTransfer.ExternalNine) (W : ThreeWings.WingSearch) (B : LastPattern.EightBound) (R : Estimates) (C : TwoCases) :
    IntegralTurns.TwentySeven :=
  twentySeven Q (earlier_of S₆ E₆ S₇ S₃ T D O Z N X W B) R C

/-- **Four trees at 30 rays** (080c) without the hypothesis `TwentySeven`. -/
theorem four_trees_30 (Q : FourCalculations) (A : FlatTwelve.Earlier) (R : Estimates) (C : TwoCases) (S₆ : SixUntouched.SixSearch) (E₆ : SixUntouched.Earlier)
    {V : Type} [Fintype V] {x : V → E} {O : ValuationSubring ℝ} (hx : IsKS x) (hn : Fintype.card V = 30) (hc : Covered x) (hT : numBases x = 12)
    {K : V → Frame (orthGraph x) → Prop} (hK : Selection (fun v F => v ∈ F) (Integral x O) K) : 4 ≤ trees K :=
  FourTrees.four_trees_30 (FourTrees.from_searches S₆ E₆).1 (twentySeven Q A R C) (FourTrees.from_searches S₆ E₆).2 hx hn hc hT hK

/-- **"No colouring" is needed**: one single ray misses no ten bases. -/
theorem single_ray (x : Fin 1 → E) : ¬∀ v, 10 ≤ ((bases (orthGraph x)).filter fun t => v ∉ t).card := by
  intro h
  have h1 := h 0
  have h2 := Finset.card_le_univ ((bases (orthGraph x)).filter fun t => (0 : Fin 1) ∉ t)
  rw [Fintype.card_finset, Fintype.card_fin] at h2
  omega

end TenAway
