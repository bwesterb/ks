import SmallThreeColours.Closure

/-! # 3 vertices: 2 graphs made of triangles, 1 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order3

set_option maxRecDepth 1000000

def a0 : CoveredGraphs.Tree := (.node (.node .leaf 0x0 0x210 .leaf) 0xee 0x0 .leaf)
def b0 : CoveredGraphs.Tree := (.node .leaf 0xee 0x444 .leaf)
def R : List ℕ := [0, 1, 2]
theorem hR : R = List.range 3 := by decide +kernel
def K : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (1, 3, 0, 1), (2, 6, 0, 2), (4, 4, 1, 1), (5, 7, 1, 2), (8, 8, 2, 2)]
theorem hK : K = keys 3 := by decide +kernel
/-- The graphs all of whose edges lie in triangles. -/
def A : CoveredGraphs.Tree := a0
/-- The states. -/
def B : CoveredGraphs.Tree := b0

theorem b0_ok : b0.All (ok 3 B (List.range 3) (keys 3)) := all_ok hR hK (by decide +kernel)
theorem a0_ok : a0.All (CoveredGraphs.okA 3 A B) := CoveredGraphs.Fast.soundA (by decide +kernel)

/-- **The search of 073 for 3 vertices**: no graph is left. -/
theorem survivors : ThreeColours.Survivors 3 [] := SmallThreeColours.survivors (A := A) (B := B) (by decide +kernel) a0_ok b0_ok

end SmallThreeColours.Order3
