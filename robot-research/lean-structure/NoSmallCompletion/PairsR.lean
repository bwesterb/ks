import NoSmallCompletion.Checks

/-! # Pairs of old rays, placement R -/

open scoped InnerProductSpace
open TriangleRules NineTriples

namespace NoSmallCompletion

set_option maxRecDepth 100000

theorem pairsR0 : pairsC true tableR 0 := by unfold pairsC; decide +kernel
theorem pairsR1 : pairsC true tableR 1 := by unfold pairsC; decide +kernel
theorem pairsR2 : pairsC true tableR 2 := by unfold pairsC; decide +kernel
theorem pairsR3 : pairsC true tableR 3 := by unfold pairsC; decide +kernel

end NoSmallCompletion
