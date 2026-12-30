import FourStarts.ListsC2

/-! # The kernel tests the lists: 13 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t13_15 : chk 12 22 N12 957 N13 960 Z13_15 = true := by decide +kernel
lemma t13_16 : chk 12 22 N12 957 N13 1024 Z13_16 = true := by decide +kernel
lemma t13_17 : chk 12 22 N12 957 N13 1088 Z13_17 = true := by decide +kernel
lemma s13_0 : tots 13 N13 0 256 = true := by decide +kernel
lemma s13_1 : tots 13 N13 256 256 = true := by decide +kernel
end FourStarts
