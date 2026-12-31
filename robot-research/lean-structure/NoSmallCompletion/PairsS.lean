import NoSmallCompletion.Checks

/-! # Pairs of old rays, placement S -/

open scoped InnerProductSpace
open TriangleRules NineTriples

namespace NoSmallCompletion

set_option maxRecDepth 100000

theorem pairsS0 : pairsC false tableS 0 := by unfold pairsC; decide +kernel
theorem pairsS1 : pairsC false tableS 1 := by unfold pairsC; decide +kernel
theorem pairsS2 : pairsC false tableS 2 := by unfold pairsC; decide +kernel
theorem pairsS3 : pairsC false tableS 3 := by unfold pairsC; decide +kernel

end NoSmallCompletion
