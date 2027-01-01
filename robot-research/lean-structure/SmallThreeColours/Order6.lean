import SmallThreeColours.Closure

/-! # 6 vertices: 4 graphs made of triangles, 2 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order6

set_option maxRecDepth 1000000

def a0 : CoveredGraphs.Tree := (.node (.node (.node .leaf 0x0 0x543210542310524310254310542130524130254130521430251430215430542103524103254103521403251403215403521043251043215043210543 .leaf) 0x628c00000 0x543210453210435210543201453201435201543021453021435021543210 .leaf) 0x628c03146 0x0 (.node .leaf 0x7a8c22900 0x0 .leaf))
def b0 : CoveredGraphs.Tree := (.node (.node .leaf 0x628c03146 0x53241035214032510491224 .leaf) 0x723928452 0x60684 .leaf)
def R : List ℕ := [0, 1, 2, 3, 4, 5]
theorem hR : R = List.range 6 := by decide +kernel
def K : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (1, 6, 0, 1), (2, 12, 0, 2), (3, 18, 0, 3), (4, 24, 0, 4), (5, 30, 0, 5), (7, 7, 1, 1), (8, 13, 1, 2), (9, 19, 1, 3), (10, 25, 1, 4), (11, 31, 1, 5), (14, 14, 2, 2), (15, 20, 2, 3), (16, 26, 2, 4), (17, 32, 2, 5), (21, 21, 3, 3), (22, 27, 3, 4), (23, 33, 3, 5), (28, 28, 4, 4), (29, 34, 4, 5), (35, 35, 5, 5)]
theorem hK : K = keys 6 := by decide +kernel
/-- The graphs all of whose edges lie in triangles. -/
def A : CoveredGraphs.Tree := a0
/-- The states. -/
def B : CoveredGraphs.Tree := b0

theorem b0_ok : b0.All (ok 6 B (List.range 6) (keys 6)) := all_ok hR hK (by decide +kernel)
theorem a0_ok : a0.All (CoveredGraphs.okA 6 A B) := CoveredGraphs.Fast.soundA (by decide +kernel)

/-- **The search of 073 for 6 vertices**: no graph is left. -/
theorem survivors : ThreeColours.Survivors 6 [] := SmallThreeColours.survivors (A := A) (B := B) (by decide +kernel) a0_ok b0_ok

end SmallThreeColours.Order6
