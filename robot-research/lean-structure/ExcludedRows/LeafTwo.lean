import ExcludedRows.LeafOneB

/-!
# The table for the leaves
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace ExcludedRows

set_option maxRecDepth 100000

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner BlockedCandidates TwentyFiveExtra
open PatternRule (dir)

theorem lft_25 : lftAt 75 = true := by decide +kernel
theorem lft_26 : lftAt 78 = true := by decide +kernel
theorem lft_27 : lftAt 81 = true := by decide +kernel
theorem lft_28 : lftAt 84 = true := by decide +kernel
theorem lft_29 : lftAt 87 = true := by decide +kernel
theorem lft_30 : lftAt 90 = true := by decide +kernel
theorem lft_31 : lftAt 93 = true := by decide +kernel
theorem lft_32 : lftAt 96 = true := by decide +kernel
theorem lft_33 : lftAt 99 = true := by decide +kernel
theorem lft_34 : lftAt 102 = true := by decide +kernel
theorem lft_35 : lftAt 105 = true := by decide +kernel
theorem lft_36 : lftAt 108 = true := by decide +kernel

end ExcludedRows
