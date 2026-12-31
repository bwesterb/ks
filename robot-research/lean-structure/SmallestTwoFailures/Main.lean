import SmallestTwoFailures.Count
import SmallestTwoFailures.Failures

/-! # Two disjoint failures of proper three-colouring need thirty rays (049zzj): the main theorems -/

open OneCopy RigidFifteen

namespace SmallestTwoFailures

/-- **Section 1**, no hypothesis: the families with thirty rays. -/
theorem main_families : Families := families
/-- **Section 3**, no hypothesis: they are ninety up to orthogonal maps. -/
theorem main_ninety : Ninety := ninety
/-- **Section 2**: thirty is the least, and nothing else has thirty. -/
theorem main_least (h1 : Enumeration) (h2 : TwoLoose) (h3 : Room) : Least := least h1 h2 h3
/-- **Section 4**: with 31 rays two disjoint copies leave three rays of degree two. -/
theorem main_thirty_one (h1 : Room) (h2 : Tight) : ThirtyOne := thirty_one h1 h2
/-- **The consequence** for ray-critical systems. -/
theorem main_no_two_copies (h1 : Room) (h2 : Tight) : NoTwoCopies := no_two_copies h1 h2
/-- **What remains** for ray-critical systems: Yu-Oh and eighteen. -/
theorem main_remains (h1 : Enumeration) (h2 : TwoLoose) (h3 : SixteenTests) (h4 : FifteenSixteen) (h5 : Room) (h6 : Tight) : Remains RayCritical := remains_critical h1 h2 h3 h4 h5 h6
/-- The same for covered systems without a KS colouring, from `OneCopy.Positions`. -/
theorem main_remains_covered (h1 : Enumeration) (h2 : TwoLoose) (h3 : SixteenTests) (h4 : FifteenSixteen) (h5 : Positions) : Remains fun X => BalancedCuts.AllCovered rep X ∧ ¬Colourable X :=
  remains_covered h1 h2 h3 h4 h5

end SmallestTwoFailures
