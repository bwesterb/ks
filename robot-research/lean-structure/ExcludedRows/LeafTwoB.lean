import ExcludedRows.LeafTwo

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

theorem lft_37 : lftAt 111 = true := by decide +kernel
theorem lft_38 : lftAt 114 = true := by decide +kernel
theorem lft_39 : lftAt 117 = true := by decide +kernel
theorem lft_40 : lftAt 120 = true := by decide +kernel
theorem lft_41 : lftAt 123 = true := by decide +kernel
theorem lft_42 : lftAt 126 = true := by decide +kernel
theorem lft_43 : lftAt 129 = true := by decide +kernel
theorem lft_44 : lftAt 132 = true := by decide +kernel
theorem lft_45 : lftAt 135 = true := by decide +kernel
theorem lft_46 : lftAt 138 = true := by decide +kernel
theorem lft_47 : lftAt 141 = true := by decide +kernel
theorem lft_48 : lftAt 144 = true := by decide +kernel


end ExcludedRows
