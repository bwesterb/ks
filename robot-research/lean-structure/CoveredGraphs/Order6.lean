import CoveredGraphs.Fast

/-! # 6 vertices: 4 graphs made of triangles, 2 covered graphs (made by `search/data.py`), checked by the kernel -/

namespace CoveredGraphs.Order6

set_option maxRecDepth 1000000

def a0 : Tree := .node (.node (.node .leaf 0x0 0x543210542310524310254310542130524130254130521430251430215430542103524103254103521403251403215403521043251043215043210543 .leaf) 0x285891a14 0x0 .leaf) 0x628c00000 0x543210453210435210543201453201435201543021453021435021531420 (.node .leaf 0x7a8c22900 0x0 .leaf)

def b0 : Tree := .node (.node .leaf 0x285891a14 0x54321450321034521430521452301432501543210345210432105 .leaf) 0x2c5891a34 0x0 .leaf

/-- The graphs all of whose edges lie in triangles. -/
def A : Tree := a0
/-- The covered graphs. -/
def B : Tree := b0

theorem a0_ok : a0.All (okA 6 A B) := Fast.soundA (by decide +kernel)
theorem b0_ok : b0.All (okB 6 B) := Fast.soundB (by decide +kernel)

/-- **Every covered square-free graph on 6 vertices is one of the 2 in `B`.** -/
theorem complete : Complete 6 B := CoveredGraphs.complete (by decide +kernel) a0_ok b0_ok

end CoveredGraphs.Order6
