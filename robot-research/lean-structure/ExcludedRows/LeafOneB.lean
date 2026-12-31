import ExcludedRows.LeafOne

/-!
# The table for the leaves, continued
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace ExcludedRows

set_option maxRecDepth 100000

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner BlockedCandidates TwentyFiveExtra
open PatternRule (dir)

theorem lft_12 : lftAt 36 = true := by decide +kernel
theorem lft_13 : lftAt 39 = true := by decide +kernel
theorem lft_14 : lftAt 42 = true := by decide +kernel
theorem lft_15 : lftAt 45 = true := by decide +kernel
theorem lft_16 : lftAt 48 = true := by decide +kernel
theorem lft_17 : lftAt 51 = true := by decide +kernel
theorem lft_18 : lftAt 54 = true := by decide +kernel
theorem lft_19 : lftAt 57 = true := by decide +kernel
theorem lft_20 : lftAt 60 = true := by decide +kernel
theorem lft_21 : lftAt 63 = true := by decide +kernel
theorem lft_22 : lftAt 66 = true := by decide +kernel
theorem lft_23 : lftAt 69 = true := by decide +kernel
theorem lft_24 : lftAt 72 = true := by decide +kernel

end ExcludedRows
