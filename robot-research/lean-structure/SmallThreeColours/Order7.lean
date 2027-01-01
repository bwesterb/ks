import SmallThreeColours.Closure

/-! # 7 vertices: 6 graphs made of triangles, 2 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order7

set_option maxRecDepth 1000000

def a0 : CoveredGraphs.Tree := (.node (.node (.node .leaf 0x0 0x65432106534210635421036542106532410635241036524106325410362541032654106532140635214036521406325140362514032651406321540362154032615403216540653210463521043652104632510436251043265104632150436215043261504321650463210543621054326105432160543210654 .leaf) 0xc28600000000 0x6543210564321054632106543120564312054631206541320564132054613206543210654310256431025463102654130256413025461302654320165410325641032546103265430216540321 (.node .leaf 0xc28600c28600 0x632510436251043265104632150436215043261504632105436210543261054 .leaf)) 0xf28608920000 0x65432106543210645321063254106324510 (.node (.node .leaf 0xf29e089210a2 0x0 .leaf) 0xfe86089220c2 0x0 .leaf))
def b0 : CoveredGraphs.Tree := (.node (.node .leaf 0xf29e089210a2 0x288454 .leaf) 0xfe86089220c2 0x405454 .leaf)
def R : List ℕ := [0, 1, 2, 3, 4, 5, 6]
theorem hR : R = List.range 7 := by decide +kernel
def K : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (1, 7, 0, 1), (2, 14, 0, 2), (3, 21, 0, 3), (4, 28, 0, 4), (5, 35, 0, 5), (6, 42, 0, 6), (8, 8, 1, 1), (9, 15, 1, 2), (10, 22, 1, 3), (11, 29, 1, 4), (12, 36, 1, 5), (13, 43, 1, 6), (16, 16, 2, 2), (17, 23, 2, 3), (18, 30, 2, 4), (19, 37, 2, 5), (20, 44, 2, 6), (24, 24, 3, 3), (25, 31, 3, 4), (26, 38, 3, 5), (27, 45, 3, 6), (32, 32, 4, 4), (33, 39, 4, 5), (34, 46, 4, 6), (40, 40, 5, 5), (41, 47, 5, 6), (48, 48, 6, 6)]
theorem hK : K = keys 7 := by decide +kernel
/-- The graphs all of whose edges lie in triangles. -/
def A : CoveredGraphs.Tree := a0
/-- The states. -/
def B : CoveredGraphs.Tree := b0

theorem b0_ok : b0.All (ok 7 B (List.range 7) (keys 7)) := all_ok hR hK (by decide +kernel)
theorem a0_ok : a0.All (CoveredGraphs.okA 7 A B) := CoveredGraphs.Fast.soundA (by decide +kernel)

/-- **The search of 073 for 7 vertices**: no graph is left. -/
theorem survivors : ThreeColours.Survivors 7 [] := SmallThreeColours.survivors (A := A) (B := B) (by decide +kernel) a0_ok b0_ok

end SmallThreeColours.Order7
