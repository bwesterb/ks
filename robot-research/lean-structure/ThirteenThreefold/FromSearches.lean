import ThirteenThreefold.Main
import ThreeCuts.FromSearches
import SixUntouched.Main

/-!
# The theorem from the searches alone

`at_most_three_searches`: 057zh, 056as and 056bm replaced by their own searches (libraries SixUntouched, ThreeCuts, NineCover).  What remains are finite searches and the
earlier results collected in `SixUntouched.Earlier`, among them 047f.
-/

namespace ThirteenThreefold

/-- **057zi from searches**: `SixSearch` (057zh) with `Earlier`, `CutSearch` (056as), `NineCover.Searches` (056bm), `NineTransfer.Searches` (056ar), `SevenSearch` (056e),
`StarSearch` (057zi). -/
theorem at_most_three_searches (S : SixUntouched.SixSearch) (A : SixUntouched.Earlier) (C : ThreeCuts.CutSearch) (S₉ : NineCover.Searches) (S' : NineTransfer.Searches)
    (H₇ : SevenApart30.SevenSearch) (N : StarSearch) : AtMostThree :=
  at_most_three_cuts (SixUntouched.everyPlane S A) C (NineCover.external_nine S₉) S' H₇ A.interiors N

end ThirteenThreefold
