import SmallThreeColours.Join16x3

/-! # 16 vertices: 288 graphs made of triangles, 86912 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order16

set_option maxRecDepth 1000000

theorem bt254_ok : bt254.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt126_ok, by decide +kernel, bt253_ok⟩

/-- **The search of 073 for 16 vertices**: no graph is left. -/
theorem survivors : ThreeColours.Survivors 16 [] := SmallThreeColours.survivors (A := A) (B := B) (by decide +kernel) a0_ok bt254_ok

end SmallThreeColours.Order16
