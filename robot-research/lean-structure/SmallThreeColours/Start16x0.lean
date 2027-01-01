import SmallThreeColours.Check16x0
import SmallThreeColours.Check16x1
import SmallThreeColours.Check16x2
import SmallThreeColours.Check16x3
import SmallThreeColours.Check16x4
import SmallThreeColours.Check16x5
import SmallThreeColours.Check16x6
import SmallThreeColours.Check16x7
import SmallThreeColours.Check16x8
import SmallThreeColours.Check16x9

/-! # 16 vertices: the 288 graphs made of triangles, checked in parts, so that 4 GB suffice -/

namespace SmallThreeColours.Order16

open CoveredGraphs (Tree)

set_option maxRecDepth 1000000

/-- The left part, the right part, and the root alone. -/
def lf : Tree → Tree | .leaf => .leaf | .node l _ _ _ => l
def rt : Tree → Tree | .leaf => .leaf | .node _ _ _ r => r
def tp : Tree → Tree | .leaf => .leaf | .node _ c P _ => .node .leaf c P .leaf

theorem all_split {p : ℕ → ℕ → Bool} {T : Tree} (a : (lf T).All p) (h : (tp T).All p) (b : (rt T).All p) : T.All p := by
  cases T with
  | leaf => trivial
  | node l c P r => exact ⟨a, h.2.1, b⟩

theorem a0_llll : Tree.All (CoveredGraphs.okA 16 A B) (lf (lf (lf (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_lllr : Tree.All (CoveredGraphs.okA 16 A B) (rt (lf (lf (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_lllt : Tree.All (CoveredGraphs.okA 16 A B) (tp (lf (lf (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_llrl : Tree.All (CoveredGraphs.okA 16 A B) (lf (rt (lf (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_llrr : Tree.All (CoveredGraphs.okA 16 A B) (rt (rt (lf (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_llrt : Tree.All (CoveredGraphs.okA 16 A B) (tp (rt (lf (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_llt : Tree.All (CoveredGraphs.okA 16 A B) (tp (lf (lf a0))) := CoveredGraphs.Fast.soundA (by decide +kernel)
theorem a0_lrll : Tree.All (CoveredGraphs.okA 16 A B) (lf (lf (rt (lf a0)))) := CoveredGraphs.Fast.soundA (by decide +kernel)

end SmallThreeColours.Order16
