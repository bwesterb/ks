import SmallThreeColours.Closure

/-! # 1 vertices: 1 graphs made of triangles, 0 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order1

set_option maxRecDepth 1000000

def a0 : CoveredGraphs.Tree := (.node .leaf 0x0 0x0 .leaf)
def b0 : CoveredGraphs.Tree := .leaf
def R : List ℕ := [0]
theorem hR : R = List.range 1 := by decide +kernel
def K : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0)]
theorem hK : K = keys 1 := by decide +kernel
/-- The graphs all of whose edges lie in triangles. -/
def A : CoveredGraphs.Tree := a0
/-- The states. -/
def B : CoveredGraphs.Tree := b0

theorem b0_ok : b0.All (ok 1 B (List.range 1) (keys 1)) := all_ok hR hK (by decide +kernel)
theorem a0_ok : a0.All (CoveredGraphs.okA 1 A B) := CoveredGraphs.Fast.soundA (by decide +kernel)

/-- **The search of 073 for 1 vertices**: no graph is left. -/
theorem survivors : ThreeColours.Survivors 1 [] := SmallThreeColours.survivors (A := A) (B := B) (by decide +kernel) a0_ok b0_ok

end SmallThreeColours.Order1
