import SmallThreeColours.Closure

/-! # 4 vertices: 2 graphs made of triangles, 0 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order4

set_option maxRecDepth 1000000

def a0 : CoveredGraphs.Tree := (.node (.node .leaf 0x0 0x3210320130210321 .leaf) 0x6ac0 0x0 .leaf)
def b0 : CoveredGraphs.Tree := .leaf
def R : List ℕ := [0, 1, 2, 3]
theorem hR : R = List.range 4 := by decide +kernel
def K : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (1, 4, 0, 1), (2, 8, 0, 2), (3, 12, 0, 3), (5, 5, 1, 1), (6, 9, 1, 2), (7, 13, 1, 3), (10, 10, 2, 2), (11, 14, 2, 3), (15, 15, 3, 3)]
theorem hK : K = keys 4 := by decide +kernel
/-- The graphs all of whose edges lie in triangles. -/
def A : CoveredGraphs.Tree := a0
/-- The states. -/
def B : CoveredGraphs.Tree := b0

theorem b0_ok : b0.All (ok 4 B (List.range 4) (keys 4)) := all_ok hR hK (by decide +kernel)
theorem a0_ok : a0.All (CoveredGraphs.okA 4 A B) := CoveredGraphs.Fast.soundA (by decide +kernel)

/-- **The search of 073 for 4 vertices**: no graph is left. -/
theorem survivors : ThreeColours.Survivors 4 [] := SmallThreeColours.survivors (A := A) (B := B) (by decide +kernel) a0_ok b0_ok

end SmallThreeColours.Order4
