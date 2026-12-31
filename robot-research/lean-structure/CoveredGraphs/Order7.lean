import CoveredGraphs.Fast

/-! # 7 vertices: 6 graphs made of triangles, 2 covered graphs (made by `search/data.py`), checked by the kernel -/

namespace CoveredGraphs.Order7

set_option maxRecDepth 1000000

def a0 : Tree := .node (.node (.node .leaf 0x0 0x65432106534210635421036542106532410635241036524106325410362541032654106532140635214036521406325140362514032651406321540362154032615403216540653210463521043652104632510436251043265104632150436215043261504321650463210543621054326105432160543210654 .leaf) 0xc28600000000 0x6543210564321054632106543120564312054631206541320564132054613206543210654310256431025463102654130256413025461302654320165410325641032546103265430216540321 (.node .leaf 0xc28600c28600 0x641530246153024165302641350246135024163502641305246130524163052 .leaf)) 0xda6c24382828 0x0 (.node (.node .leaf 0xf28608920000 0x65241306524130625413064152306412530 .leaf) 0xfe2428382848 0x0 .leaf)

def b0 : Tree := .node (.node .leaf 0xda6c24382828 0x0 .leaf) 0xfe2428382848 0x0 .leaf

/-- The graphs all of whose edges lie in triangles. -/
def A : Tree := a0
/-- The covered graphs. -/
def B : Tree := b0

theorem a0_ok : a0.All (okA 7 A B) := Fast.soundA (by decide +kernel)
theorem b0_ok : b0.All (okB 7 B) := Fast.soundB (by decide +kernel)

/-- **Every covered square-free graph on 7 vertices is one of the 2 in `B`.** -/
theorem complete : Complete 7 B := CoveredGraphs.complete (by decide +kernel) a0_ok b0_ok

end CoveredGraphs.Order7
