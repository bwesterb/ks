import PromotedCentres.Total
import PromotedCentres.Table
import PromotedCentres.Angular
import WeightedWinners.Main

/-!
# The statements of `Statement.lean`

`winnerRule`, `winnerSum` (`Select.lean`), `projection` (`Table.lean`), `angular` (`Angular.lean`), and here the theorem.
-/

open Classical TriangleRules

namespace PromotedCentres

/-- **At least 35 extra right angles**, for graphs. -/
theorem thirtyFiveGraph : ThirtyFiveGraph := thirtyFive_of angular projection

/-- **At least 35 extra right angles**, for real rays with four bow-ties and three loose bases. -/
theorem thirtyFive : ThirtyFive := fun x h _ _ hP => thirtyFiveGraph _ x (WeightedWinners.sys_of_pieces h hP)

/-- The same for a smallest system with 29 rays and 11 bases, three of them loose. -/
theorem thirtyFiveSmallest : ThirtyFiveSmallest := by
  intro V _ x h hn hT hl
  obtain ⟨b, L, W, hP, hb⟩ := ThreeLoose.pieces_of_count h hl (by omega)
  obtain rfl : b = 4 := by omega
  exact thirtyFive x h.ks L W hP

end PromotedCentres
