import CoveredGraphs.Fast

/-! # 4 vertices: 2 graphs made of triangles, 0 covered graphs (made by `search/data.py`), checked by the kernel -/

namespace CoveredGraphs.Order4

set_option maxRecDepth 1000000

def a0 : Tree := .node (.node .leaf 0x0 0x3210320130210321 .leaf) 0x6ac0 0x0 .leaf

def b0 : Tree := .leaf

/-- The graphs all of whose edges lie in triangles. -/
def A : Tree := a0
/-- The covered graphs. -/
def B : Tree := b0

theorem a0_ok : a0.All (okA 4 A B) := Fast.soundA (by decide +kernel)
theorem b0_ok : b0.All (okB 4 B) := Fast.soundB (by decide +kernel)

/-- **Every covered square-free graph on 4 vertices is one of the 0 in `B`.** -/
theorem complete : Complete 4 B := CoveredGraphs.complete (by decide +kernel) a0_ok b0_ok

end CoveredGraphs.Order4
