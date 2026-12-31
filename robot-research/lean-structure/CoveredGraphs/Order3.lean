import CoveredGraphs.Fast

/-! # 3 vertices: 2 graphs made of triangles, 1 covered graphs (made by `search/data.py`), checked by the kernel -/

namespace CoveredGraphs.Order3

set_option maxRecDepth 1000000

def a0 : Tree := .node (.node .leaf 0x0 0x210 .leaf) 0xee 0x0 .leaf

def b0 : Tree := .node .leaf 0xee 0x0 .leaf

/-- The graphs all of whose edges lie in triangles. -/
def A : Tree := a0
/-- The covered graphs. -/
def B : Tree := b0

theorem a0_ok : a0.All (okA 3 A B) := Fast.soundA (by decide +kernel)
theorem b0_ok : b0.All (okB 3 B) := Fast.soundB (by decide +kernel)

/-- **Every covered square-free graph on 3 vertices is one of the 1 in `B`.** -/
theorem complete : Complete 3 B := CoveredGraphs.complete (by decide +kernel) a0_ok b0_ok

end CoveredGraphs.Order3
