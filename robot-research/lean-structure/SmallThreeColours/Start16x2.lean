import SmallThreeColours.Start16x1

/-! # 16 vertices: the 288 graphs made of triangles, checked in parts, so that 4 GB suffice -/

namespace SmallThreeColours.Order16

open CoveredGraphs (Tree)

set_option maxRecDepth 1000000

theorem a0_rllr : Tree.All (CoveredGraphs.okA 16 A B) (rt (lf (lf (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rllt : Tree.All (CoveredGraphs.okA 16 A B) (tp (lf (lf (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rlrl : Tree.All (CoveredGraphs.okA 16 A B) (lf (rt (lf (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rlrr : Tree.All (CoveredGraphs.okA 16 A B) (rt (rt (lf (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rlrt : Tree.All (CoveredGraphs.okA 16 A B) (tp (rt (lf (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rlt : Tree.All (CoveredGraphs.okA 16 A B) (tp (lf (rt a0))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rrll : Tree.All (CoveredGraphs.okA 16 A B) (lf (lf (rt (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rrlr : Tree.All (CoveredGraphs.okA 16 A B) (rt (lf (rt (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)

end SmallThreeColours.Order16
