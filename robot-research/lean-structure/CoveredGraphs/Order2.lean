import CoveredGraphs.Fast

/-! # 2 vertices: 1 graphs made of triangles, 0 covered graphs (made by `search/data.py`), checked by the kernel -/

namespace CoveredGraphs.Order2

set_option maxRecDepth 1000000

def a0 : Tree := .node .leaf 0x0 0x0 .leaf

def b0 : Tree := .leaf

/-- The graphs all of whose edges lie in triangles. -/
def A : Tree := a0
/-- The covered graphs. -/
def B : Tree := b0

theorem a0_ok : a0.All (okA 2 A B) := Fast.soundA (by decide +kernel)
theorem b0_ok : b0.All (okB 2 B) := Fast.soundB (by decide +kernel)

/-- **Every covered square-free graph on 2 vertices is one of the 0 in `B`.** -/
theorem complete : Complete 2 B := CoveredGraphs.complete (by decide +kernel) a0_ok b0_ok

end CoveredGraphs.Order2
