import SmallThreeColours.Closure

/-! # 5 vertices: 3 graphs made of triangles, 1 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order5

set_option maxRecDepth 1000000

def a0 : CoveredGraphs.Tree := (.node (.node .leaf 0x0 0x43210431204132014320431024130214302410321403210432 .leaf) 0xca6000 0x432103421032410 (.node .leaf 0xfa6232 0x0 .leaf))
def b0 : CoveredGraphs.Tree := (.node .leaf 0xfa6232 0x10514 .leaf)
def R : List ℕ := [0, 1, 2, 3, 4]
theorem hR : R = List.range 5 := by decide +kernel
def K : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (1, 5, 0, 1), (2, 10, 0, 2), (3, 15, 0, 3), (4, 20, 0, 4), (6, 6, 1, 1), (7, 11, 1, 2), (8, 16, 1, 3), (9, 21, 1, 4), (12, 12, 2, 2), (13, 17, 2, 3), (14, 22, 2, 4), (18, 18, 3, 3), (19, 23, 3, 4), (24, 24, 4, 4)]
theorem hK : K = keys 5 := by decide +kernel
/-- The graphs all of whose edges lie in triangles. -/
def A : CoveredGraphs.Tree := a0
/-- The states. -/
def B : CoveredGraphs.Tree := b0

theorem b0_ok : b0.All (ok 5 B (List.range 5) (keys 5)) := all_ok hR hK (by decide +kernel)
theorem a0_ok : a0.All (CoveredGraphs.okA 5 A B) := CoveredGraphs.Fast.soundA (by decide +kernel)

/-- **The search of 073 for 5 vertices**: no graph is left. -/
theorem survivors : ThreeColours.Survivors 5 [] := SmallThreeColours.survivors (A := A) (B := B) (by decide +kernel) a0_ok b0_ok

end SmallThreeColours.Order5
