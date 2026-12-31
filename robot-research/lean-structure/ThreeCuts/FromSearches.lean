import ThreeCuts.Main
import NineCover.Main

/-!
# The theorem from the searches alone

`at_least_three_searches`: 056bm replaced by its own searches (library NineCover) and 057zg by 057zh, whose proof is the library SixUntouched.
-/

namespace ThreeCuts

/-- **056as from searches**: `NineCover.Searches` (056bm), `NineTransfer.Searches` (056ar), `CutSearch` (056as), and 057zh. -/
theorem at_least_three_searches (H : EveryPlane) (S : NineCover.Searches) (S' : NineTransfer.Searches) (N : CutSearch) : AtLeastThree :=
  at_least_three H.low (NineCover.external_nine S) S' N

end ThreeCuts
