import FourStarts.ListsB

/-! # The kernel tests the lists: 13 vertices (written by `num/runs.py`) -/

namespace FourStarts

set_option maxRecDepth 1000000

lemma t13_0 : chk 12 22 N12 957 N13 0 Z13_0 = true := by decide +kernel
lemma t13_1 : chk 12 22 N12 957 N13 64 Z13_1 = true := by decide +kernel
lemma t13_2 : chk 12 22 N12 957 N13 128 Z13_2 = true := by decide +kernel
lemma t13_3 : chk 12 22 N12 957 N13 192 Z13_3 = true := by decide +kernel
lemma t13_4 : chk 12 22 N12 957 N13 256 Z13_4 = true := by decide +kernel
end FourStarts
