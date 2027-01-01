import SmallThreeColours.Start16x0

/-! # 16 vertices: the 288 graphs made of triangles, checked in parts, so that 4 GB suffice -/

namespace SmallThreeColours.Order16

open CoveredGraphs (Tree)

set_option maxRecDepth 1000000

theorem a0_lrlr : Tree.All (CoveredGraphs.okA 16 A B) (rt (lf (rt (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_lrlt : Tree.All (CoveredGraphs.okA 16 A B) (tp (lf (rt (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_lrrl : Tree.All (CoveredGraphs.okA 16 A B) (lf (rt (rt (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_lrrr : Tree.All (CoveredGraphs.okA 16 A B) (rt (rt (rt (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_lrrt : Tree.All (CoveredGraphs.okA 16 A B) (tp (rt (rt (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_lrt : Tree.All (CoveredGraphs.okA 16 A B) (tp (rt (lf a0))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_lt : Tree.All (CoveredGraphs.okA 16 A B) (tp (lf a0)) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rlll : Tree.All (CoveredGraphs.okA 16 A B) (lf (lf (lf (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)

end SmallThreeColours.Order16
