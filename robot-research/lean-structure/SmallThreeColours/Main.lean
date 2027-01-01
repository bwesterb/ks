import SmallThreeColours.Order1
import SmallThreeColours.Order2
import SmallThreeColours.Order3
import SmallThreeColours.Order4
import SmallThreeColours.Order5
import SmallThreeColours.Order6
import SmallThreeColours.Order7
import SmallThreeColours.Order8
import SmallThreeColours.Order9
import SmallThreeColours.Order10
import SmallThreeColours.Order11
import SmallThreeColours.Order12
import SmallThreeColours.Order13
import SmallThreeColours.Order14
import SmallThreeColours.Order15
import SmallThreeColours.Order16
import CoveredGraphs.Main
import ThreeColours.Main

/-! # 073 through sixteen rays, and what follows, without a search as hypothesis -/

open SevenAndThree (RealRays)

namespace SmallThreeColours

/-- **The search of 073 through 14 vertices.** -/
theorem search14 : ∀ n ≤ 14, ThreeColours.Survivors n [] := by
  intro n hn
  interval_cases n
  · intro G _ _ h3; exact (h3 ⟨SimpleGraph.Coloring.mk (fun v => v.elim0) fun {v} => v.elim0⟩).elim
  exacts [Order1.survivors, Order2.survivors, Order3.survivors, Order4.survivors, Order5.survivors, Order6.survivors, Order7.survivors, Order8.survivors, Order9.survivors, Order10.survivors,
    Order11.survivors, Order12.survivors, Order13.survivors, Order14.survivors]

/-- **The search of 073 through 16 vertices.** -/
theorem search16 : ThreeColours.Search16 := by
  intro n hn
  rcases Nat.lt_or_ge n 15 with h | h
  · exact search14 n (by omega)
  · have : n = 15 ∨ n = 16 := by omega
    rcases this with rfl | rfl
    exacts [Order15.survivors, Order16.survivors]

/-- **073**: every family of at most 16 real rays covered by bases has a proper three-colouring. -/
theorem threeColours16 : ThreeColours.ThreeColours16 := ThreeColours.threeColours16 search16

/-- **073, section 1**: at most 16 rays on each side and no crossing base: at least nine crossing pairs. -/
theorem nineCrossings16 : ThreeColours.NineCrossings16 := (ThreeColours.main073_16 search16).2

/-- **084, 084b**: the tables of `SphericalMixtures`, without a hypothesis. -/
theorem tables : SphericalMixtures.Table ∧ SphericalMixtures.PieceTable := CoveredGraphs.tables threeColours16

end SmallThreeColours
