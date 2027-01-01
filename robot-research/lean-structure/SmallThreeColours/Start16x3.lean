import SmallThreeColours.Start16x2

/-! # 16 vertices: the 288 graphs made of triangles, checked in parts, so that 4 GB suffice -/

namespace SmallThreeColours.Order16

open CoveredGraphs (Tree)

set_option maxRecDepth 1000000

theorem a0_rrlt : Tree.All (CoveredGraphs.okA 16 A B) (tp (lf (rt (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rrrl : Tree.All (CoveredGraphs.okA 16 A B) (lf (rt (rt (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rrrr : Tree.All (CoveredGraphs.okA 16 A B) (rt (rt (rt (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rrrt : Tree.All (CoveredGraphs.okA 16 A B) (tp (rt (rt (rt a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rrt : Tree.All (CoveredGraphs.okA 16 A B) (tp (rt (rt a0))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_rt : Tree.All (CoveredGraphs.okA 16 A B) (tp (rt a0)) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_okt : Tree.All (CoveredGraphs.okA 16 A B) (tp a0) := CoveredGraphs.Fast.soundA (by decide +kernel)

theorem a0_lll : Tree.All (CoveredGraphs.okA 16 A B) (lf (lf (lf a0))) := all_split a0_llll a0_lllt a0_lllr
theorem a0_llr : Tree.All (CoveredGraphs.okA 16 A B) (rt (lf (lf a0))) := all_split a0_llrl a0_llrt a0_llrr
theorem a0_ll : Tree.All (CoveredGraphs.okA 16 A B) (lf (lf a0)) := all_split a0_lll a0_llt a0_llr
theorem a0_lrl : Tree.All (CoveredGraphs.okA 16 A B) (lf (rt (lf a0))) := all_split a0_lrll a0_lrlt a0_lrlr
theorem a0_lrr : Tree.All (CoveredGraphs.okA 16 A B) (rt (rt (lf a0))) := all_split a0_lrrl a0_lrrt a0_lrrr
theorem a0_lr : Tree.All (CoveredGraphs.okA 16 A B) (rt (lf a0)) := all_split a0_lrl a0_lrt a0_lrr
theorem a0_l : Tree.All (CoveredGraphs.okA 16 A B) (lf a0) := all_split a0_ll a0_lt a0_lr
theorem a0_rll : Tree.All (CoveredGraphs.okA 16 A B) (lf (lf (rt a0))) := all_split a0_rlll a0_rllt a0_rllr
theorem a0_rlr : Tree.All (CoveredGraphs.okA 16 A B) (rt (lf (rt a0))) := all_split a0_rlrl a0_rlrt a0_rlrr
theorem a0_rl : Tree.All (CoveredGraphs.okA 16 A B) (lf (rt a0)) := all_split a0_rll a0_rlt a0_rlr
theorem a0_rrl : Tree.All (CoveredGraphs.okA 16 A B) (lf (rt (rt a0))) := all_split a0_rrll a0_rrlt a0_rrlr
theorem a0_rrr : Tree.All (CoveredGraphs.okA 16 A B) (rt (rt (rt a0))) := all_split a0_rrrl a0_rrrt a0_rrrr
theorem a0_rr : Tree.All (CoveredGraphs.okA 16 A B) (rt (rt a0)) := all_split a0_rrl a0_rrt a0_rrr
theorem a0_r : Tree.All (CoveredGraphs.okA 16 A B) (rt a0) := all_split a0_rl a0_rt a0_rr
theorem a0_ok : Tree.All (CoveredGraphs.okA 16 A B) a0 := all_split a0_l a0_okt a0_r

end SmallThreeColours.Order16
