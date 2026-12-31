import CoveredGraphs.Fast

/-! # 5 vertices: 3 graphs made of triangles, 1 covered graphs (made by `search/data.py`), checked by the kernel -/

namespace CoveredGraphs.Order5

set_option maxRecDepth 1000000

def a0 : Tree := .node (.node .leaf 0x0 0x43210431204132014320431024130214302410321403210432 .leaf) 0xca6000 0x431203412031420 (.node .leaf 0xf94714 0x0 .leaf)

def b0 : Tree := .node .leaf 0xf94714 0x0 .leaf

/-- The graphs all of whose edges lie in triangles. -/
def A : Tree := a0
/-- The covered graphs. -/
def B : Tree := b0

theorem a0_ok : a0.All (okA 5 A B) := Fast.soundA (by decide +kernel)
theorem b0_ok : b0.All (okB 5 B) := Fast.soundB (by decide +kernel)

/-- **Every covered square-free graph on 5 vertices is one of the 1 in `B`.** -/
theorem complete : Complete 5 B := CoveredGraphs.complete (by decide +kernel) a0_ok b0_ok

end CoveredGraphs.Order5
